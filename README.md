# Put-Call Parity and No-Arbitrage Option Bounds in Lean 4 (`Mathlib4`)

Machine-checked formalization over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`).

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Statistics Signals & Finance / Quantitative Finance

## Verification
- `lake env lean QuantFinanceModel.lean` → **exit code `0`** (0 errors, 0 `sorry`, 0 `admit`).
- `#print axioms put_call_parity_bounds_e2e` → `[propext, Classical.choice, Quot.sound]`.
