"""Fast, leak-free baseline premise ranker on docs/archive/ml/ml_tuples_enriched.jsonl.

Compares:
  1. Frequency baseline (ranks premises strictly by `train` occurrence count)
  2. TF-IDF nearest-neighbor premise ranker (cosine similarity over statement,
     docstring, and import tokens via an inverted index, trained strictly on `train`)

Anti-leakage guarantees:
  - Filters strictly to `is_duplicate_statement == False`
  - Uses ONLY `split == "train"` to build IDF tables, inverted index, and premise priors
  - Evaluates on `split == "val"` and held-out `split == "test"` without tuning on `test`

Outputs (written to docs/archive/ml/):
  - premise_ranker_metrics.json
  - premise_ranker_preds_sample.jsonl (200 held-out test predictions)

Scope note:
  Offline retrieval metrics are empirical proxies on syntactic premise links;
  they do NOT certify that a predicted premise closes a proof in the Lean 4 kernel.
"""
from __future__ import annotations

import json
import math
import re
import time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

MOD24_ROOT = Path(__file__).resolve().parents[2]
ML_DIR = MOD24_ROOT / "docs" / "archive" / "ml"
DATA_PATH = ML_DIR / "ml_tuples_enriched.jsonl"

TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
SKIP_TOKENS = {
    "theorem", "lemma", "def", "abbrev", "private", "protected", "noncomputable",
    "where", "have", "show", "from", "with", "let", "fun", "for", "and", "the",
    "that", "this", "then", "else", "true", "false", "Type", "Prop", "Sort",
}
TOP_K_NEIGHBORS = 25
MAX_DF_FRAC = 0.25  # Ignore overly ubiquitous tokens (>25% of train docs)


def tokenize(rec: dict) -> Counter[str]:
    """Build weighted token bag from statement, docstring, and imports."""
    counts: Counter[str] = Counter()
    stmt = rec.get("full_statement") or ""
    doc = rec.get("docstring") or ""
    imports = rec.get("imports") or []

    for tok in TOKEN_RE.findall(stmt):
        if len(tok) >= 2 and tok not in SKIP_TOKENS:
            counts[tok] += 2  # emphasize mathematical statement tokens
    for tok in TOKEN_RE.findall(doc):
        if len(tok) >= 3 and tok not in SKIP_TOKENS:
            counts[tok.lower()] += 1
    for imp in imports:
        counts[f"imp:{imp}"] += 1
        tail = imp.rsplit(".", 1)[-1]
        counts[f"imp_tail:{tail}"] += 1
    return counts


def true_premises(rec: dict) -> set[str]:
    return set(rec.get("used_local_premises") or []) | set(rec.get("used_mathlib_premises") or [])


def eval_predictions(preds: list[list[str]], golds: list[set[str]]) -> dict:
    ks = (1, 5, 10, 20)
    recall_sums = {k: 0.0 for k in ks}
    hit_sums = {k: 0 for k in ks}
    mrr_sum = 0.0
    n = len(golds)

    for ranked, gold in zip(preds, golds):
        g_len = len(gold)
        if g_len == 0:
            continue
        first_rank = None
        for idx, p in enumerate(ranked[:20], start=1):
            if p in gold:
                if first_rank is None:
                    first_rank = idx
        if first_rank is not None:
            mrr_sum += 1.0 / first_rank
        for k in ks:
            top = set(ranked[:k])
            inter = len(top & gold)
            recall_sums[k] += inter / g_len
            if inter > 0:
                hit_sums[k] += 1

    return {
        "n_eval": n,
        **{f"recall@{k}": round(recall_sums[k] / max(n, 1), 4) for k in ks},
        **{f"hit@{k}": round(hit_sums[k] / max(n, 1), 4) for k in ks},
        "mrr": round(mrr_sum / max(n, 1), 4),
    }


def main() -> None:
    if not DATA_PATH.exists():
        raise FileNotFoundError(f"Missing {DATA_PATH}. Run build_ml_dataset.py first.")

    t0 = time.perf_counter()
    train_recs: list[dict] = []
    val_recs: list[dict] = []
    test_recs: list[dict] = []
    dropped_dupes = 0
    dropped_empty = 0

    with DATA_PATH.open("r", encoding="utf-8") as f:
        for line in f:
            r = json.loads(line)
            if r.get("is_duplicate_statement"):
                dropped_dupes += 1
                continue
            if (r.get("n_local_premises", 0) + r.get("n_mathlib_premises", 0)) == 0:
                dropped_empty += 1
                continue
            sp = r["split"]
            if sp == "train":
                train_recs.append(r)
            elif sp == "val":
                val_recs.append(r)
            elif sp == "test":
                test_recs.append(r)

    n_train = len(train_recs)
    print(
        f"Loaded deduplicated records with premises: "
        f"train={n_train}, val={len(val_recs)}, test={len(test_recs)} "
        f"(dropped dupes={dropped_dupes}, empty={dropped_empty})"
    )

    # 1. Fit premise frequency baseline & token DF strictly on train
    prem_freq: Counter[str] = Counter()
    doc_freq: Counter[str] = Counter()
    train_tfs: list[Counter[str]] = []
    train_prems: list[set[str]] = []

    for r in train_recs:
        prems = true_premises(r)
        train_prems.append(prems)
        for p in prems:
            prem_freq[p] += 1
        tf = tokenize(r)
        train_tfs.append(tf)
        for tok in tf:
            doc_freq[tok] += 1

    freq_top20 = [p for p, _ in prem_freq.most_common(20)]

    # Keep informative tokens (2 <= df <= MAX_DF_FRAC * n_train)
    max_df = int(MAX_DF_FRAC * n_train)
    idf: dict[str, float] = {
        tok: math.log((1.0 + n_train) / (1.0 + df)) + 1.0
        for tok, df in doc_freq.items()
        if 2 <= df <= max_df
    }

    # Build L2-normalized inverted index on train
    inv_index: dict[str, list[tuple[int, float]]] = defaultdict(list)
    for idx, tf in enumerate(train_tfs):
        weights = {tok: (1.0 + math.log(cnt)) * idf[tok] for tok, cnt in tf.items() if tok in idf}
        norm = math.sqrt(sum(w * w for w in weights.values()))
        if norm == 0.0:
            continue
        inv_norm = 1.0 / norm
        for tok, w in weights.items():
            inv_index[tok].append((idx, w * inv_norm))

    def predict_knn(rec: dict, top_m: int = TOP_K_NEIGHBORS, top_k: int = 20) -> list[str]:
        tf = tokenize(rec)
        weights = {tok: (1.0 + math.log(cnt)) * idf[tok] for tok, cnt in tf.items() if tok in idf}
        norm = math.sqrt(sum(w * w for w in weights.values()))
        if norm == 0.0:
            return freq_top20[:top_k]
        inv_norm = 1.0 / norm

        sim_acc: dict[int, float] = defaultdict(float)
        for tok, w in weights.items():
            qw = w * inv_norm
            postings = inv_index.get(tok)
            if not postings or len(postings) > 2500:
                continue
            for doc_idx, dw in postings:
                sim_acc[doc_idx] += qw * dw

        if not sim_acc:
            return freq_top20[:top_k]

        neighbors = sorted(sim_acc.items(), key=lambda x: x[1], reverse=True)[:top_m]
        prem_scores: dict[str, float] = defaultdict(float)
        for doc_idx, sim in neighbors:
            for p in train_prems[doc_idx]:
                prem_scores[p] += sim

        ranked = [p for p, _ in sorted(prem_scores.items(), key=lambda x: x[1], reverse=True)[:top_k]]
        if len(ranked) < top_k:
            seen = set(ranked)
            for p in freq_top20:
                if p not in seen:
                    ranked.append(p)
                    if len(ranked) == top_k:
                        break
        return ranked

    # 2. Evaluate on val and test
    def run_eval(recs: list[dict], split_name: str) -> tuple[dict, dict, list[list[str]]]:
        golds = [true_premises(r) for r in recs]
        freq_preds = [freq_top20 for _ in recs]
        knn_preds = [predict_knn(r) for r in recs]
        freq_m = eval_predictions(freq_preds, golds)
        knn_m = eval_predictions(knn_preds, golds)
        print(f"[{split_name}] Freq baseline: {freq_m}")
        print(f"[{split_name}] TF-IDF k-NN:   {knn_m}")
        return freq_m, knn_m, knn_preds

    val_freq, val_knn, _ = run_eval(val_recs, "val")
    test_freq, test_knn, test_knn_preds = run_eval(test_recs, "test")

    elapsed_s = round(time.perf_counter() - t0, 2)

    metrics = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "elapsed_seconds": elapsed_s,
        "config": {
            "top_k_neighbors": TOP_K_NEIGHBORS,
            "max_df_frac": MAX_DF_FRAC,
            "dedup_filter": "is_duplicate_statement == False",
            "split_unit": "module (SHA-256 deterministic 80/10/10)",
        },
        "counts": {
            "train": n_train,
            "val": len(val_recs),
            "test": len(test_recs),
            "dropped_duplicates": dropped_dupes,
            "dropped_zero_premises": dropped_empty,
            "vocab_size": len(idf),
            "unique_train_premises": len(prem_freq),
        },
        "val": {
            "frequency_baseline": val_freq,
            "tfidf_knn_ranker": val_knn,
        },
        "test": {
            "frequency_baseline": test_freq,
            "tfidf_knn_ranker": test_knn,
        },
        "scope_note": (
            "Empirical offline retrieval metrics against syntactic premise links. "
            "Does not certify Lean 4 kernel solvability; pair with lean_kernel_referee.py "
            "for verified-at-kernel hit rates."
        ),
    }

    metrics_path = ML_DIR / "premise_ranker_metrics.json"
    metrics_path.write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")

    # Save 200 held-out test predictions for downstream inspection / kernel refereeing
    preds_path = ML_DIR / "premise_ranker_preds_sample.jsonl"
    with preds_path.open("w", encoding="utf-8", newline="\n") as f:
        for r, pred in zip(test_recs[:200], test_knn_preds[:200]):
            gold = sorted(true_premises(r))
            f.write(
                json.dumps(
                    {
                        "id": r["id"],
                        "repo": r["repo"],
                        "module": r["module"],
                        "name": r["name"],
                        "statement": r["full_statement"][:400],
                        "predicted_top10": pred[:10],
                        "true_premises": gold,
                        "hit_top10": any(p in gold for p in pred[:10]),
                    },
                    ensure_ascii=False,
                )
                + "\n"
            )

    print(f"Done in {elapsed_s}s. Metrics -> {metrics_path}")
    print(f"Sample test preds (200 rows) -> {preds_path}")


if __name__ == "__main__":
    main()
