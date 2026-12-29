import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Analytic lower bound for the crossing

The input is a finite set of inequalities, not an asymptotic assumption on the threshold.
The variables are real so the estimates also apply to the relaxation of the counting problem.
See `threshold.typ` §§1–5 for the reduction from a centroid branch.
-/

noncomputable section
open Filter Topology Real
namespace StarThreshold

def dyadic (p : ℝ) := (2 : ℝ) ^ (-p)
def cutoff (p : ℝ) := 1 - 1 / p^2

theorem dyadic_pos (p : ℝ) : 0 < dyadic p := by unfold dyadic; positivity

theorem dyadic_eq (p : ℝ) : dyadic p = (1/2 : ℝ)^p := by
  rw [dyadic, rpow_neg_eq_inv_rpow, one_div]

theorem dyadic_decay (k : ℕ) : Tendsto (fun p : ℝ => p^k * dyadic p) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (log 2) (log_pos (by norm_num))
  refine h.congr' ?_
  filter_upwards with p
  rw [rpow_natCast, dyadic, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), neg_mul, mul_neg]

theorem dyadic_zero : Tendsto dyadic atTop (𝓝 0) := by simpa using dyadic_decay 0

/-- Eliminate the unknown positive rescaled path length using weighted AM-GM. -/
theorem eliminate_length {p x A B y : ℝ} (hp : 0 < p) (hx : 0 < x)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : A / x + B * x^p / (p+1) ≤ y) :
    (1 + 1/p)^p * A^p * B ≤ y^(p+1) := by
  have hu : 0 ≤ (1+1/p) * A / x := by positivity
  have hv : 0 ≤ B * x^p := by positivity
  have ham := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ p / (p+1) by positivity) (show 0 ≤ 1 / (p+1) by positivity) hu hv
    (by field_simp)
  rw [show p / (p+1) * ((1+1/p)*A/x) + 1 / (p+1) * (B*x^p) =
    A/x + B*x^p/(p+1) by field_simp] at ham
  have H := Real.rpow_le_rpow (by positivity) (ham.trans h) (by positivity : 0 ≤ p+1)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu,
      ← Real.rpow_mul hv, div_mul_cancel₀ _ (by positivity : p + 1 ≠ 0),
      div_mul_cancel₀ _ (by positivity : p + 1 ≠ 0), Real.rpow_one,
      Real.div_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) ha] at H
  convert H using 1
  field_simp

private theorem power_correction (t : ℝ) :
    Tendsto (fun p : ℝ => (1-t/p^2)^p) atTop (𝓝 1) := by
  have h : Tendsto (fun p : ℝ => p * (-(t/p^2))) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := -t) |>.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
    change -t / p = _
    field_simp
  simpa only [exp_zero, sub_eq_add_neg] using
    (Real.tendsto_one_add_rpow_exp_of_tendsto (g := fun p => -(t/p^2)) h)

private theorem cutoff_one (t : ℝ) : Tendsto (fun p : ℝ => 1-t/p^2) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds (x := t) |>.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))

/-- The integral comparison retains this fraction after dropping four end terms. -/
def fraction (p : ℝ) := (1-2/p^2)^(p+1) - (1/2:ℝ)^(p+1)

theorem fraction_one : Tendsto fraction atTop (𝓝 1) := by
  have t := ((power_correction 2).mul (cutoff_one 2)).sub
    ((tendsto_rpow_atTop_of_base_lt_one (1/2) (by norm_num) (by norm_num)).mul_const (1/2))
  simp only [one_mul, zero_mul, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℝ)] with p hp
  have ha : (0:ℝ) < 1-2/p^2 := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  simp only [fraction, Real.rpow_add_one ha.ne', Real.rpow_add_one (by norm_num : (1/2:ℝ) ≠ 0)]

private theorem budget_one : Tendsto (fun p : ℝ => (1 + dyadic p)^(p+1)) atTop (𝓝 1) := by
  have h := Real.tendsto_one_add_rpow_exp_of_tendsto (g := dyadic)
    (show Tendsto (fun p => p * dyadic p) atTop (𝓝 0) by simpa using dyadic_decay 1)
  have h' := h.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add dyadic_zero)
  simp only [exp_zero, add_zero, one_mul] at h'
  refine h'.congr' ?_
  filter_upwards with p
  have := dyadic_pos p
  rw [Real.rpow_add_one (by positivity : 1 + dyadic p ≠ 0)]

theorem obstruction {C : ℝ} (hc : 1 < exp 1 * C) :
    ∀ᶠ p : ℝ in atTop, (1 + dyadic p)^(p+1) <
      (1+1/p)^p * (cutoff p)^p * (cutoff p * fraction p * C) := by
  have h := ((Real.tendsto_one_add_div_rpow_exp 1).mul (power_correction 1)).mul
    (((cutoff_one 1).mul fraction_one).mul_const C)
  simp only [mul_one, one_mul] at h
  exact budget_one.eventually_lt h hc

end StarThreshold

namespace StarThreshold

/-- Inequalities on one candidate centroid branch. `Q, D` count short and long pairs,
`b, h, K` count all, heavy, and large vertices, respectively. The last condition
is the power-integral lower bound for the chain of length K. -/
structure BranchBounds (n p b h K Q D : ℝ) : Prop where
  nontrivial : 2 ≤ b
  heavySub : h ≤ b
  largeSub : K ≤ h
  nonneg : 0 ≤ D
  budget : Q + D ≤ b
  short : (1 + dyadic p) * (b-h) ≤ Q
  heavySize : 0 < h → n/(8*p) ≤ b
  medium : h-K ≤ 24*p + (8*p/n)*p^(2*p)*h
  largeSize : 0 < K → cutoff p*n/2 ≤ b
  long : 4 ≤ K → cutoff p * n/2 *
    (((2*K-4)^(p+1) - (K-1)^(p+1)) / (p+1) / n^p) ≤ D

variable {n p b h K Q D C : ℝ}

lemma BranchBounds.pay (H : BranchBounds n p b h K Q D) :
    b * dyadic p + D ≤ h * (1 + dyadic p) := by linarith [H.budget, H.short]

/-- The exceptional set and the endpoint loss together cost at most `2h/p²`. -/
lemma BranchBounds.chain (H : BranchBounds n p b h K Q D) (hp : 3 ≤ p) (hn : 0 < n)
    (hC : n * (dyadic p)^p = C) (hsmall : 1024 * (p^4 * dyadic p) ≤ C)
    (hbase : p^2 * dyadic p ≤ 1/2) :
    4 ≤ K ∧ h*(1-2/p^2) ≤ K-2 := by
  have hp0 : 0 < p := by linarith
  have hq := dyadic_pos p
  have hq1 : dyadic p ≤ 1 := by nlinarith [show 1 ≤ p^2 by nlinarith]
  have hh : 0 < h := by
    have : 0 < b * dyadic p + D := add_pos_of_pos_of_nonneg
      (mul_pos (by linarith [H.nontrivial]) hq) H.nonneg
    exact pos_of_mul_pos_left (this.trans_le H.pay) (by positivity)
  have hsize : 64*p^3 ≤ h := by
    have hnq : 1024*p^4 ≤ n * dyadic p := by
      apply le_of_mul_le_mul_right _ hq
      calc
        _ = 1024 * (p^4 * dyadic p) := by ring
        _ ≤ n * dyadic p ^ p := hsmall.trans_eq hC.symm
        _ ≤ n * dyadic p ^ (2:ℝ) := by
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)) hn.le
        _ = n * dyadic p * dyadic p := by rw [rpow_two]; ring
    have h1 : n ≤ 8*p*b := by linarith [(div_le_iff₀ (by positivity)).mp (H.heavySize hh)]
    have h2 : b*dyadic p ≤ 2*h := by nlinarith [H.pay, H.nonneg]
    have h3 := (mul_le_mul_of_nonneg_right h1 hq.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity) :
        8*p*b*dyadic p ≤ 8*p*(2*h))
    apply le_of_mul_le_mul_left _ hp0
    linarith [hnq.trans h3]
  have hx : (8*p/n)*p^(2*p) ≤ 1/(2*p^2) := by
    have he : p^(2*p) * dyadic p^p ≤ dyadic p := by
      rw [Real.rpow_mul hp0.le, rpow_two, ← Real.mul_rpow (by positivity) hq.le]
      exact (rpow_le_rpow (by positivity) hbase hp0.le).trans_eq (dyadic_eq p).symm
    have hpow : 16*p^3 ≤ 1024*p^4 := by
      have ht : 0 ≤ p^3 := by positivity
      linarith [mul_le_mul_of_nonneg_right hp ht]
    have hfin : 16*p^3 * p^(2*p) ≤ n := by
      apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hq p)
      rw [mul_assoc, hC]
      exact (mul_le_mul hpow he (by positivity) (by positivity)).trans (by linarith)
    field_simp
    rw [mul_comm p (2:ℝ)]
    linarith
  have hmed := H.medium.trans (add_le_add_right (mul_le_mul_of_nonneg_right hx hh.le) (24*p))
  have h3 : 0 ≤ p^3 := by positivity
  have h4 : 4 ≤ K := by
    have hco : 1/(2*p^2) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hlow : p ≤ p^3 := by
      linarith [mul_le_mul_of_nonneg_right (show 1 ≤ p^2 by nlinarith) hp0.le]
    linarith [mul_le_mul_of_nonneg_right hco hh.le]
  refine ⟨h4, ?_⟩
  have hm : h-K ≤ 24*p + h/(2*p^2) := by rw [← one_div_mul_eq_div]; exact hmed
  have hh' : 24*p + 2 ≤ h/(2*p^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg p)]
  have hid : h*(1-2/p^2) = h-4*(h/(2*p^2)) := by ring
  rw [hid]
  linarith [show 0 ≤ h / (2*p^2) by positivity]

/-- The increasing power sum on the long chain gives a bound uniform in `K`. -/
lemma BranchBounds.integral (H : BranchBounds n p b h K Q D) (hp : 3 ≤ p) (hn : 0 < n)
    (hk : 4 ≤ K) (hclose : h*(1-2/p^2) ≤ K-2) :
    cutoff p * fraction p * n * h * (2*h/n)^p / (p+1) ≤ D := by
  have hp0 : 0 < p := by linarith
  have hh : 0 < h := by linarith [H.largeSub]
  have hpos : 0 < 1-2/p^2 := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have hA : 0 < cutoff p := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have hf : (2*h)^(p+1) * fraction p ≤ (2*K-4)^(p+1) - (K-1)^(p+1) := by
    rw [fraction, mul_sub, ← Real.mul_rpow (by positivity) hpos.le,
      ← Real.mul_rpow (by positivity) (by norm_num)]
    apply sub_le_sub
    · exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    · exact Real.rpow_le_rpow (by linarith) (by linarith [H.largeSub]) (by positivity)
  calc
    _ = cutoff p * n / 2 * (((2*h)^(p+1) * fraction p) / (p+1) / n^p) := by
      rw [Real.rpow_add_one (by positivity), Real.div_rpow (by positivity) hn.le]
      ring
    _ ≤ _ := le_trans (by gcongr) (H.long hk)

/-- For large real `p` with `n 2^(-p²) = C > 1/e`, the finite branch inequalities
are inconsistent. In particular none of the o(1) bounds need to be assumed. -/
theorem exclude_branches {C : ℝ} (hc : 1 < exp 1 * C) :
    ∀ᶠ p : ℝ in atTop, ∀ n : ℝ, 0 < n → n * dyadic p^p = C →
      ∀ b h K Q D, ¬ BranchBounds n p b h K Q D := by
  have hc0 : 0 < C := pos_of_mul_pos_right (by linarith : 0 < exp 1 * C) (exp_pos 1).le
  have hs := (dyadic_decay 4).const_mul 1024
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop (3:ℝ), hs.eventually_le_const hc0,
    (dyadic_decay 2).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    fraction_one.eventually_const_le (by norm_num : (0:ℝ) < 1), obstruction hc]
    with p hp hsmall hbase hf hobs
  intro n hn hC b h K Q D H
  obtain ⟨hk, hclose⟩ := H.chain hp hn hC hsmall hbase
  have hh : 0 < h := by linarith [H.largeSub]
  have hp0 : 0 < p := by linarith
  have hq := dyadic_pos p
  have hA : 0 < cutoff p := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  let x := 2*h/(n*dyadic p)
  have hx : 0 < x := by unfold x; positivity
  apply hobs.not_ge
  apply eliminate_length hp0 hx hA.le (by positivity)
  apply le_of_mul_le_mul_left _ hh
  rw [mul_add]
  apply le_trans _ H.pay
  apply add_le_add
  · rw [show h * (cutoff p / x) = cutoff p * n / 2 * dyadic p by unfold x; field_simp]
    exact mul_le_mul_of_nonneg_right (H.largeSize (by linarith)) hq.le
  · apply le_trans _ (H.integral hp hn hk hclose)
    have hxq : dyadic p * x = 2*h/n := by unfold x; field_simp
    rw [← hxq, Real.mul_rpow hq.le hx.le, ← hC]
    exact le_of_eq (by ring)

end StarThreshold
