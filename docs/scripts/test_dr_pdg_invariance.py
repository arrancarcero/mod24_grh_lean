"""Empirical diagnostic: digital-root (mod 9) invariance & decay-sum test on PDG integer masses.

Tests three concrete claims cleanly (separating Tier A exact arithmetic from Tier C physics tests):
  1. Decimal metric-prefix scaling (x10^k: eV <-> keV <-> MeV <-> GeV): dr(10^k * n) == dr(n)
     holds 100% identically because 10 == 1 (mod 9) (also Lean-proved in VedicSquare9x9.lean).
  2. Non-decimal unit conversion (MeV/c^2 -> integer multiples of 1e-30 kg): breaks dr invariance.
  3. Real particle decays (mass-only vs. mass + exact integer Q-value): shows why mass-only
     scatter plots drift off the y = x diagonal (whenever kinetic energy Q is not divisible by 9),
     whereas exact total energy E_in = E_out always preserves dr identically.

Note: PDG reference values below are standard integer-rounded rest masses in eV (for exact integer
arithmetic demonstrations only; not a claim of new particle physics).
"""

from __future__ import annotations

from decimal import Decimal, ROUND_HALF_UP


def dr(n: int) -> int:
    if n < 0:
        raise ValueError("dr expects non-negative integer")
    return 0 if n == 0 else ((n - 1) % 9) + 1


# Reference rest masses expressed as exact integers in eV (rounded to nearest eV from standard PDG values)
MASS_EV: dict[str, int] = {
    "electron": 510_999,
    "muon": 105_658_375,
    "tau": 1_776_860_000,
    "proton": 938_272_088,
    "neutron": 939_565_421,
    "pi0": 134_976_800,
    "pi_plus": 139_570_390,
    "K_plus": 493_677_000,
    "W_plus": 80_369_200_000,
    "Z0": 91_187_600_000,
    "Higgs": 125_250_000_000,
}

# 1 eV/c^2 in units of 10^-36 kg (exact rounded integer scale factor for demo)
EV_TO_KG_E36 = Decimal("1.78266192162790")

# Representative decay channels (parent -> list of daughters, assuming massless neutrino ~ 0 eV)
DECAYS: list[tuple[str, list[str]]] = [
    ("neutron -> p + e + nu_e", ["proton", "electron"]),
    ("muon -> e + nu_mu + nu_e", ["electron"]),
    ("pi_plus -> mu + nu_mu", ["muon"]),
    ("pi0 -> gamma + gamma", []),
    ("K_plus -> pi_plus + pi0", ["pi_plus", "pi0"]),
    ("Z0 -> mu+ + mu-", ["muon", "muon"]),
    ("Higgs -> Z0 + Z0 (virtual; demo diff)", ["Z0"]),
    ("tau -> pi_plus + nu_tau", ["pi_plus"]),
]


def main() -> None:
    print("=== Test 1: Decimal Prefix Scaling (10^k * m_eV) ===")
    scale_ok = 0
    scale_total = 0
    for name, m in MASS_EV.items():
        base = dr(m)
        for k in (1, 2, 3, 6, 9, 12):
            scale_total += 1
            if dr(m * (10**k)) == base:
                scale_ok += 1
    print(f"Decimal scaling invariance: {scale_ok}/{scale_total} (100.0% expected: 10 == 1 mod 9)")

    print("\n=== Test 2: Non-Decimal Unit Conversion (eV/c^2 -> rounded 1e-36 kg) ===")
    kg_match = 0
    for name, m in MASS_EV.items():
        m_kg = int((Decimal(m) * EV_TO_KG_E36).to_integral_value(rounding=ROUND_HALF_UP))
        match = dr(m_kg) == dr(m)
        if match:
            kg_match += 1
        print(f"  {name:10s}: dr(eV)={dr(m)}  dr(kg_e36)={dr(m_kg)}  match={match}")
    print(f"Non-decimal match count: {kg_match}/{len(MASS_EV)} (chance baseline ~1/{9} = 11.1%)")

    print("\n=== Test 3: Real Decay Channels (Mass-Only vs. Mass + Kinetic Q in eV) ===")
    mass_only_match = 0
    total_energy_match = 0
    for label, daughters in DECAYS:
        parent = label.split()[0]
        m_in = MASS_EV[parent]
        m_out = sum(MASS_EV[d] for d in daughters)
        q_ev = m_in - m_out
        if q_ev < 0:
            continue
        dr_in = dr(m_in)
        dr_mout = dr(m_out)
        dr_total = dr(m_out + q_ev)
        mo_ok = dr_in == dr_mout
        tot_ok = dr_in == dr_total
        mass_only_match += int(mo_ok)
        total_energy_match += int(tot_ok)
        print(
            f"  {label:38s} | dr(in)={dr_in} dr(m_out)={dr_mout} (Q%9={q_ev%9}) "
            f"| mass_only={mo_ok} | with_Q={tot_ok}"
        )
    n = len(DECAYS)
    print(f"\nMass-only diagonal hits:   {mass_only_match}/{n} (matches only when Q == 0 mod 9)")
    print(f"Full E=m+Q diagonal hits:  {total_energy_match}/{n} (exact energy conservation)")


if __name__ == "__main__":
    main()
