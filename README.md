# European Option Pricing & Put–Call Parity Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25655862.svg)](https://doi.org/10.5281/zenodo.25655862)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of **European option payoffs**, **Put–Call Parity**, intrinsic no-arbitrage bounds, and an explicit arbitrage violation counterexample (`leanprover/lean4:v4.38.0-rc2`).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Statistics Signals & Finance / `Quantitative Finance`

## Library Overview (`QuantFinanceLibrary.lean` / `Module/Proof.lean`)

**1 core structure:** `OptionMarket` (spot, strike, discount factor `d ∈ (0, 1]`, call price, put price).

**13 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
- `callPayoff_nonneg` / `putPayoff_nonneg` — payoff non-negativity.
- `payoff_parity` — exact terminal identity `max 0 (ST - K) - max 0 (K - ST) = ST - K`.
- `call_eq_of_parity` / `put_eq_of_parity` — explicit parity pricing formulas.
- `call_lower_bound` / `call_intrinsic_bound` — `max 0 (S - K * d) ≤ C`.
- `put_lower_bound` / `put_intrinsic_bound` — `max 0 (K * d - S) ≤ P`.
- `discounted_strike_le` — `K * d ≤ K` for `d ≤ 1, K ≥ 0`.
- `arbitrage_violation_counterexample` — formal mispriced-option counterexample with `parityGap > 0`.
- **`put_call_parity_bounds_e2e`** — end-to-end no-arbitrage theorem.

### Verification Status
- `lake env lean QuantFinanceLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Quick Start
```bash
git clone https://github.com/flakeman/quant-finance-put-call-parity.git
cd quant-finance-put-call-parity
lake env lean QuantFinanceLibrary.lean
```

## Citation
```bibtex
@software{kulanov2026_quant_finance_put_call_parity,
  author = {Kulanov, Vladimir},
  title = {European Option Pricing and Put-Call Parity Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25655862},
  url = {https://github.com/flakeman/quant-finance-put-call-parity}
}
```
