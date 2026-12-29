import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace StarThreshold

open Finset Set

/-- Lower power-sum comparison: each right endpoint value bounds the integral over
its unit interval from above. -/
lemma integral_le_sum_succ_rpow (a b : ℕ) (hab : a ≤ b) (p : ℝ) (hp : 0 < p) :
    ((b : ℝ) ^ (p + 1) - (a : ℝ) ^ (p + 1)) / (p + 1) ≤
      ∑ t ∈ Finset.Ico a b, ((t : ℝ) + 1) ^ p := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Set.Icc (a : ℝ) (b : ℝ)) :=
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp.le).mono
      (fun x hx => le_trans (Nat.cast_nonneg a) hx.1)
  have h := MonotoneOn.integral_le_sum_Ico hab hmono
  rw [integral_rpow (Or.inl (by linarith))] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Upper power-sum comparison: each left endpoint value is bounded by the integral
over its unit interval. -/
lemma sum_rpow_le_integral (a b : ℕ) (hab : a ≤ b) (p : ℝ) (hp : 0 < p) :
    (∑ t ∈ Finset.Ico a b, (t : ℝ) ^ p) ≤
      ((b : ℝ) ^ (p + 1) - (a : ℝ) ^ (p + 1)) / (p + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Set.Icc (a : ℝ) (b : ℝ)) :=
    (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hp.le).mono
      (fun x hx => le_trans (Nat.cast_nonneg a) hx.1)
  have h := MonotoneOn.sum_le_integral_Ico hab hmono
  rw [integral_rpow (Or.inl (by linarith))] at h
  exact h

end StarThreshold
