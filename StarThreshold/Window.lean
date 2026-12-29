import StarThreshold.Lower
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The real-exponent window and rounding with the correct parity. -/
open Real Filter Topology
noncomputable section
namespace StarThreshold

def probe (c : ℝ) (n : ℕ) := √(logb 2 n + c)

theorem log_shift (c : ℝ) : Tendsto (fun n : ℕ => logb 2 n + c) atTop atTop := by
  have ht := (Real.tendsto_logb_atTop (show (1:ℝ) < 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro a
  filter_upwards [ht.eventually (eventually_ge_atTop (a-c))] with n hn
  change a-c ≤ logb 2 (n:ℝ) at hn
  linarith

theorem probe_grows (c : ℝ) : Tendsto (probe c) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (log_shift c)

theorem probe_sq (c : ℝ) : ∀ᶠ n : ℕ in atTop, (probe c n)^2 = logb 2 n + c := by
  filter_upwards [(log_shift c).eventually (eventually_ge_atTop 0)] with n hn
  exact Real.sq_sqrt hn

theorem probe_identity (c : ℝ) : ∀ᶠ n : ℕ in atTop,
    (n:ℝ) * dyadic (probe c n) ^ (probe c n) = dyadic c := by
  filter_upwards [probe_sq c, eventually_gt_atTop 0] with n he hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [dyadic, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), neg_mul, ← sq, he,
    neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (logb 2 n),
    Real.rpow_logb (by norm_num) (by norm_num) hn', ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  rfl

theorem dyadic_gt {c : ℝ} (hc : c < logb 2 (exp 1)) : 1 < exp 1 * dyadic c := by
  rw [dyadic, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
    one_lt_div (by positivity)]
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) (exp_pos 1)).mp hc

theorem dyadic_lt {c : ℝ} (hc : logb 2 (exp 1) < c) : exp 1 * dyadic c < 1 := by
  rw [dyadic, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
    div_lt_one (by positivity)]
  exact (Real.logb_lt_iff_lt_rpow (by norm_num) (exp_pos 1)).mp hc

/-- The target path size before rounding. -/
def target (c : ℝ) (n : ℕ) := (n:ℝ) * dyadic (probe c n) * (1 + 1 / probe c n)

def leaves (c : ℝ) (n : ℕ) := ⌊((n:ℝ) - target c n + 1) / 2⌋₊
def pathSize (c : ℝ) (n : ℕ) := n - 2 * leaves c n

lemma target_range (c : ℝ) : ∀ᶠ n : ℕ in atTop,
    4 ≤ target c n ∧ target c n ≤ (n:ℝ) / 2 := by
  have ht := dyadic_zero.comp (probe_grows c)
  filter_upwards [probe_identity c, (probe_grows c).eventually (eventually_ge_atTop 2),
      ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4),
      ht.eventually_le_const (show (0:ℝ) < dyadic c / 4 from div_pos (dyadic_pos c) (by norm_num))]
      with n he hp hq hc
  let p := probe c n
  have hpos := dyadic_pos p
  have hp' : 2 ≤ p := hp
  change dyadic p ≤ 1 / 4 at hq
  change dyadic p ≤ dyadic c / 4 at hc
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have htop : (n:ℝ) * dyadic p ≤ (n:ℝ)/4 := by nlinarith
  have hbot : 4 ≤ (n:ℝ) * dyadic p := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ dyadic c := by linarith
      _ = (n:ℝ) * dyadic p ^ p := he.symm
      _ ≤ (n:ℝ) * dyadic p ^ (2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hp') hn
      _ = _ := by rw [rpow_two]; ring
  have hi : 1/p ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hi0 : 0 ≤ 1/p := by positivity
  change 4 ≤ (n:ℝ) * dyadic p * (1 + 1/p) ∧ (n:ℝ) * dyadic p * (1 + 1/p) ≤ _
  constructor <;> nlinarith [show 0 ≤ (n:ℝ) * dyadic p by positivity]

theorem rounding (c : ℝ) : ∀ᶠ n : ℕ in atTop,
    3 ≤ pathSize c n ∧ 1 ≤ leaves c n ∧ pathSize c n + 2 * leaves c n = n ∧
      |(pathSize c n:ℝ) - target c n| ≤ 1 := by
  filter_upwards [target_range c, eventually_ge_atTop 8] with n h hn
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (leaves c n:ℝ) ≤ ((n:ℝ) - target c n + 1)/2 := Nat.floor_le (by linarith [h.2])
  have h₂ : ((n:ℝ) - target c n + 1)/2 < (leaves c n:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : 2 * leaves c n + 3 ≤ n := by
    exact_mod_cast (show 2 * (leaves c n:ℝ) + 3 ≤ (n:ℝ) by linarith [h.1])
  unfold pathSize
  refine ⟨by omega, ?_, by omega, ?_⟩
  · exact_mod_cast (show (1:ℝ) ≤ leaves c n by linarith [h.2])
  · rw [Nat.cast_sub (by omega : 2 * leaves c n ≤ n), Nat.cast_mul, Nat.cast_ofNat, abs_le]
    constructor <;> linarith

end StarThreshold
