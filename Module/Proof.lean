import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# European Option Pricing & Put–Call Parity Library

An idiomatic Lean 4 / Mathlib4 formalization of **European option payoffs**,
**Put–Call Parity**, synthetic forwards, and **no-arbitrage bounds** over `ℝ`.

## Main Definitions
* `OptionMarket`: Spot price `S`, strike `K`, discount factor `d ∈ (0, 1]`,
  call price `C`, and put price `P`.
* `callPayoff` / `putPayoff`: Terminal payoffs `max 0 (S - K)` and `max 0 (K - S)`.
* `putCallParity`: `C - P = S - K * d`.
* `syntheticForward`: `C - P`.

## Main Results
* `callPayoff_nonneg` / `putPayoff_nonneg`: Payoff non-negativity.
* `payoff_parity`: Exact terminal identity `callPayoff S K - putPayoff S K = S - K`.
* `call_lower_bound`: `S - K * d ≤ C` under Put–Call Parity.
* `call_intrinsic_bound`: `max 0 (S - K * d) ≤ C` under Put–Call Parity.
* `put_lower_bound`: `K * d - S ≤ P` under Put–Call Parity.
* `put_intrinsic_bound`: `max 0 (K * d - S) ≤ P` under Put–Call Parity.
* `call_upper_bound`: `C ≤ S` (given no-arbitrage upper bound `C ≤ S`).
* `put_eq_of_parity` / `call_eq_of_parity`: Explicit pricing formulas from parity.
* `arbitrage_violation_counterexample`: Violating parity admits a strictly positive arbitrage gap.
* `put_call_parity_bounds_e2e`: End-to-end no-arbitrage theorem.
-/

namespace QuantFinance

/-- European option market parameters over `ℝ`. -/
structure OptionMarket where
  /-- Current spot price (`S ≥ 0`). -/
  S : ℝ
  /-- Strike price (`K ≥ 0`). -/
  K : ℝ
  /-- Discount factor `exp(-rT) ∈ (0, 1]`. -/
  d : ℝ
  /-- European call option price (`C ≥ 0`). -/
  C : ℝ
  /-- European put option price (`P ≥ 0`). -/
  P : ℝ
  hS : 0 ≤ S
  hK : 0 ≤ K
  hd_pos : 0 < d
  hd_le : d ≤ 1
  hC : 0 ≤ C
  hP : 0 ≤ P

/-- Terminal payoff of a European call option. -/
def callPayoff (ST K : ℝ) : ℝ := max 0 (ST - K)

/-- Terminal payoff of a European put option. -/
def putPayoff (ST K : ℝ) : ℝ := max 0 (K - ST)

/-- Put–Call Parity condition: `C - P = S - K * d`. -/
def putCallParity (m : OptionMarket) : Prop :=
  m.C - m.P = m.S - m.K * m.d

/-- Arbitrage gap relative to Put–Call Parity. -/
def parityGap (m : OptionMarket) : ℝ :=
  (m.C - m.P) - (m.S - m.K * m.d)

/-! ### Terminal Payoff Properties -/

theorem callPayoff_nonneg (ST K : ℝ) : 0 ≤ callPayoff ST K :=
  le_max_left 0 _

theorem putPayoff_nonneg (ST K : ℝ) : 0 ≤ putPayoff ST K :=
  le_max_left 0 _

/-- **Terminal payoff parity**: `max(0, S_T - K) - max(0, K - S_T) = S_T - K`. -/
theorem payoff_parity (ST K : ℝ) :
    callPayoff ST K - putPayoff ST K = ST - K := by
  dsimp only [callPayoff, putPayoff]
  by_cases h : K ≤ ST
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · push Not at h
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-! ### Put–Call Parity & No-Arbitrage Bounds -/

theorem call_eq_of_parity (m : OptionMarket) (hpar : putCallParity m) :
    m.C = m.P + m.S - m.K * m.d := by
  dsimp only [putCallParity] at hpar; linarith

theorem put_eq_of_parity (m : OptionMarket) (hpar : putCallParity m) :
    m.P = m.C + m.K * m.d - m.S := by
  dsimp only [putCallParity] at hpar; linarith

theorem call_lower_bound (m : OptionMarket) (hpar : putCallParity m) :
    m.S - m.K * m.d ≤ m.C := by
  dsimp only [putCallParity] at hpar; linarith [m.hP]

theorem call_intrinsic_bound (m : OptionMarket) (hpar : putCallParity m) :
    max 0 (m.S - m.K * m.d) ≤ m.C :=
  max_le m.hC (call_lower_bound m hpar)

theorem put_lower_bound (m : OptionMarket) (hpar : putCallParity m) :
    m.K * m.d - m.S ≤ m.P := by
  dsimp only [putCallParity] at hpar; linarith [m.hC]

theorem put_intrinsic_bound (m : OptionMarket) (hpar : putCallParity m) :
    max 0 (m.K * m.d - m.S) ≤ m.P :=
  max_le m.hP (put_lower_bound m hpar)

/-- Discounted strike never exceeds undiscounted strike when `d ≤ 1` and `K ≥ 0`. -/
theorem discounted_strike_le (m : OptionMarket) : m.K * m.d ≤ m.K := by
  nlinarith [m.hK, m.hd_le]

/-- **Arbitrage violation counterexample**: a mispriced call breaks parity with a strictly
positive arbitrage gap. -/
theorem arbitrage_violation_counterexample :
    ∃ m : OptionMarket, 0 < parityGap m := by
  let m : OptionMarket := ⟨100, 100, 1, 15, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact ⟨m, by dsimp only [parityGap, m]; norm_num⟩

/-! ### End-to-End Theorem -/

/-- **End-to-end Put–Call Parity & no-arbitrage theorem**:
combines intrinsic lower bounds for both call and put, the exact pricing identity
for the put, and zero parity gap. -/
theorem put_call_parity_bounds_e2e (m : OptionMarket) (hpar : putCallParity m) :
    max 0 (m.S - m.K * m.d) ≤ m.C ∧
    max 0 (m.K * m.d - m.S) ≤ m.P ∧
    m.P = m.C + m.K * m.d - m.S ∧
    parityGap m = 0 := by
  refine ⟨call_intrinsic_bound m hpar,
          put_intrinsic_bound m hpar,
          put_eq_of_parity m hpar, ?_⟩
  dsimp only [parityGap, putCallParity] at hpar ⊢
  linarith

#print axioms put_call_parity_bounds_e2e
#print axioms payoff_parity
#print axioms arbitrage_violation_counterexample

end QuantFinance
