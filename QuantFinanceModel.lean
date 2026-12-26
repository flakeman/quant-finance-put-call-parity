import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace QuantFinance

/-- European option market parameters over `ℝ`. -/
structure OptionMarket where
  S : ℝ          -- spot price ≥ 0
  K : ℝ          -- strike price ≥ 0
  d : ℝ          -- discount factor in (0, 1]
  C : ℝ          -- call price ≥ 0
  P : ℝ          -- put price ≥ 0
  hS : 0 ≤ S
  hK : 0 ≤ K
  hd_pos : 0 < d
  hd_le : d ≤ 1
  hC : 0 ≤ C
  hP : 0 ≤ P

/-- Put–Call Parity: `C - P = S - K * d`. -/
def putCallParity (m : OptionMarket) : Prop :=
  m.C - m.P = m.S - m.K * m.d

/-- End-to-end no-arbitrage theorem:
under Put–Call Parity, the European call satisfies both the lower intrinsic bound
`S - K * d ≤ C` and non-negativity `0 ≤ C`, and `P = C + K * d - S`. -/
theorem put_call_parity_bounds_e2e (m : OptionMarket) (hpar : putCallParity m) :
    m.S - m.K * m.d ≤ m.C ∧ 0 ≤ m.C ∧ m.P = m.C + m.K * m.d - m.S := by
  dsimp only [putCallParity] at hpar
  refine ⟨by linarith [m.hP], m.hC, by linarith⟩

#print axioms put_call_parity_bounds_e2e

end QuantFinance
