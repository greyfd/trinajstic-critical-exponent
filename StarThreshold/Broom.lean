import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Filter Topology
open scoped Topology

namespace StarThreshold

private lemma tendsto_rpow_mul_two_rpow_neg (a : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun i => (u i) ^ a * (2 : ℝ) ^ (-u i)) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (Real.log 2) hlog2).comp hu).congr' ?_
  filter_upwards with i
  rw [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring_nf

private lemma log_bounds_of_pos {b : ℝ} (hb : 0 < b) :
    (b - 1) / b ≤ Real.log b ∧ Real.log b ≤ b - 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv, inv_eq_one_div] at h
    have h' : (1 : ℝ) / b - 1 = -((b - 1) / b) := by
      field_simp [hb.ne']
      ring_nf
    linarith
  · exact Real.log_le_sub_one_of_pos hb

private lemma tendsto_mul_log_of_tendsto_mul_sub {a b : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop (𝓝 1))
    (hab : Tendsto (fun i => a i * (b i - 1)) atTop (𝓝 l)) :
    Tendsto (fun i => a i * Real.log (b i)) atTop (𝓝 l) := by
  have hbpos : ∀ᶠ i in atTop, 0 < b i := hb.eventually (Ioi_mem_nhds zero_lt_one)
  have hanonneg : ∀ᶠ i in atTop, 0 ≤ a i := ha.eventually (eventually_ge_atTop 0)
  have hlow : Tendsto (fun i => (a i * (b i - 1)) / b i) atTop (𝓝 l) := by
    have h := hab.mul (hb.inv₀ one_ne_zero)
    simpa [div_eq_mul_inv] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hab ?_ ?_
  · filter_upwards [hanonneg, hbpos] with i hai hbi
    have hrewrite : (a i * (b i - 1)) / b i = a i * ((b i - 1) / b i) := by ring_nf
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left (log_bounds_of_pos hbi).1 hai
  · filter_upwards [hanonneg, hbpos] with i hai hbi
    exact mul_le_mul_of_nonneg_left (log_bounds_of_pos hbi).2 hai

theorem broom_eventual_bound
    (p n k : ℕ → ℝ)
    (hp : Tendsto p atTop atTop)
    (hn2 : ∀ᶠ i in atTop, 2 < n i)
    (hk0 : ∀ᶠ i in atTop, 0 < k i)
    {C : ℝ} (hCpos : 0 < C) (hCexp : Real.exp 1 * C < 1)
    (hC : ∀ᶠ i in atTop, n i * ((2 : ℝ) ^ (-p i)) ^ (p i) = C)
    (hk : ∀ᶠ i in atTop, |k i - n i * ((2 : ℝ) ^ (-p i)) * (1 + 1 / p i)| ≤ 1) :
    ∀ᶠ i in atTop,
      n i - k i +
          (n i - k i) * ((2 : ℝ) ^ (-p i)) *
            (1 + (k i - 2) / (n i - 2)) ^ (p i) +
          ((n i - k i) * k i / (p i + 1) + k i ^ 2 / 2) *
            (k i / (n i - 2)) ^ (p i) <
        n i - 1 := by
  let q : ℕ → ℝ := fun i => (2 : ℝ) ^ (-p i)
  let u : ℕ → ℝ := fun i => (k i - 2) / (n i - 2)
  let s : ℕ → ℝ := fun i => 1 + u i
  let r : ℕ → ℝ := fun i => k i / (n i * q i)
  let A : ℕ → ℝ := fun i => (n i - k i) * q i * s i ^ p i
  let B : ℕ → ℝ := fun i =>
    ((n i - k i) * k i / (p i + 1) + k i ^ 2 / 2) * (k i / (n i - 2)) ^ (p i)
  let aRatio : ℕ → ℝ := fun i => ((n i - k i) / n i) * s i ^ p i
  let bRatio : ℕ → ℝ := fun i => B i / (n i * q i)
  let rRatio : ℕ → ℝ := fun i => (k i - 1) / (n i * q i)

  have hCq : ∀ᶠ i in atTop, n i * q i ^ p i = C := by
    simpa [q] using hC
  have hkq : ∀ᶠ i in atTop,
      |k i - n i * q i * (1 + 1 / p i)| ≤ 1 := by
    simpa [q] using hk

  have hp_pos : ∀ᶠ i in atTop, 0 < p i := hp.eventually (eventually_gt_atTop 0)
  have hp_ge1 : ∀ᶠ i in atTop, 1 ≤ p i := hp.eventually (eventually_ge_atTop 1)
  have hp_ge2 : ∀ᶠ i in atTop, 2 ≤ p i := hp.eventually (eventually_ge_atTop 2)
  have hq_pos : ∀ i, 0 < q i := fun i => Real.rpow_pos_of_pos (by norm_num) _
  have hq_le_one : ∀ᶠ i in atTop, q i ≤ 1 := by
    filter_upwards [hp_pos] with i hpi
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hn_pos : ∀ᶠ i in atTop, 0 < n i := by
    filter_upwards [hn2] with i hi
    linarith

  have hqpow_eq : ∀ i, q i ^ p i = (2 : ℝ) ^ (-(p i) ^ 2) := by
    intro i
    dsimp [q]
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    congr 1
    ring_nf

  have hpq0 : Tendsto (fun i => p i * q i) atTop (𝓝 0) := by
    simpa [q, Real.rpow_one] using tendsto_rpow_mul_two_rpow_neg 1 hp
  have hp2q0 : Tendsto (fun i => p i ^ 2 * q i) atTop (𝓝 0) := by
    simpa [q, Real.rpow_two] using tendsto_rpow_mul_two_rpow_neg 2 hp
  have hq_zero : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hpq0
    · exact Eventually.of_forall fun i => (hq_pos i).le
    · filter_upwards [hp_ge1] with i hi
      have hqnonneg := (hq_pos i).le
      calc
        q i = 1 * q i := by ring_nf
        _ ≤ p i * q i := mul_le_mul_of_nonneg_right hi hqnonneg

  have hnq_eq : ∀ᶠ i in atTop, n i * q i = C * (2 : ℝ) ^ (p i * (p i - 1)) := by
    filter_upwards [hCq, hn_pos] with i hCi hni
    have hqpos : 0 < q i := hq_pos i
    have hqpow_pos : 0 < q i ^ p i := Real.rpow_pos_of_pos hqpos (p i)
    have hqpow_ne : q i ^ p i ≠ 0 := hqpow_pos.ne'
    have hn_eq : n i = C / q i ^ p i := by
      rw [eq_div_iff hqpow_ne]
      exact hCi
    calc
      n i * q i = (C / q i ^ p i) * q i := by rw [hn_eq]
      _ = C * (q i / q i ^ p i) := by ring_nf
      _ = C * q i ^ (1 - p i) := by
        rw [Real.rpow_sub hqpos 1 (p i), Real.rpow_one]
      _ = C * (2 : ℝ) ^ ((-p i) * (1 - p i)) := by
        dsimp [q]
        rw [← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      _ = C * (2 : ℝ) ^ (p i * (p i - 1)) := by
        rw [show (-p i) * (1 - p i) = p i * (p i - 1) by ring_nf]

  have hpoly_atTop : Tendsto (fun i => p i * (p i - 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hp
    filter_upwards [hp_ge2] with i hi
    nlinarith
  have htwo_pow_atTop : Tendsto (fun i => (2 : ℝ) ^ (p i * (p i - 1))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp hpoly_atTop
  have hnq_atTop : Tendsto (fun i => n i * q i) atTop atTop := by
    refine (Tendsto.const_mul_atTop hCpos htwo_pow_atTop).congr' ?_
    filter_upwards [hnq_eq] with i hi
    exact hi.symm
  have hnq_ne : ∀ᶠ i in atTop, n i * q i ≠ 0 :=
    hnq_atTop.eventually (eventually_ne_atTop 0)
  have hinv_nq : Tendsto (fun i => (n i * q i)⁻¹) atTop (𝓝 0) :=
    hnq_atTop.inv_tendsto_atTop

  have hn_atTop : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hnq_atTop
    filter_upwards [hn_pos, hq_le_one] with i hni hqi
    have h := mul_le_mul_of_nonneg_left hqi hni.le
    simpa using h
  have hn_ge_four : ∀ᶠ i in atTop, 4 ≤ n i :=
    hn_atTop.eventually (eventually_ge_atTop 4)
  have hn_sub_atTop : Tendsto (fun i => n i - 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hn_atTop (b + 2)] with i hi
    linarith
  have hinv_nsub : Tendsto (fun i => (n i - 2)⁻¹) atTop (𝓝 0) :=
    hn_sub_atTop.inv_tendsto_atTop

  have hp_sq_atTop : Tendsto (fun i => p i ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hp
    filter_upwards [hp_ge1] with i hi
    have hpnonneg : 0 ≤ p i := by linarith
    calc
      p i = p i * 1 := by ring_nf
      _ ≤ p i * p i := mul_le_mul_of_nonneg_left hi hpnonneg
      _ = p i ^ 2 := by ring_nf

  have hp2_two_neg_sq0 :
      Tendsto (fun i => p i ^ 2 * (2 : ℝ) ^ (-(p i) ^ 2)) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_rpow_mul_two_rpow_neg 1 hp_sq_atTop
  have hp_le_sq : ∀ᶠ i in atTop, p i ≤ p i ^ 2 := by
    filter_upwards [hp_ge1] with i hi
    have hpnonneg : 0 ≤ p i := by linarith
    calc
      p i = p i * 1 := by ring_nf
      _ ≤ p i * p i := mul_le_mul_of_nonneg_left hi hpnonneg
      _ = p i ^ 2 := by ring_nf
  have hp_two_neg_sq0 :
      Tendsto (fun i => p i * (2 : ℝ) ^ (-(p i) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hp2_two_neg_sq0
    · filter_upwards [hp_pos] with i hpi
      exact mul_nonneg hpi.le (Real.rpow_pos_of_pos (by norm_num) _).le
    · filter_upwards [hp_le_sq, hp_pos] with i hle hpi
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos (by norm_num) _).le
  have hpqpow0 : Tendsto (fun i => p i * q i ^ p i) atTop (𝓝 0) := by
    refine hp_two_neg_sq0.congr' ?_
    filter_upwards with i
    rw [hqpow_eq i]

  have hp_div_n : Tendsto (fun i => p i / n i) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i => (p i * q i ^ p i) / C) atTop (𝓝 0) := by
      simpa using hpqpow0.div_const C
    refine h0.congr' ?_
    filter_upwards [hCq, hn_pos] with i hCi hni
    have hqpow_ne : q i ^ p i ≠ 0 :=
      (Real.rpow_pos_of_pos (hq_pos i) (p i)).ne'
    rw [← hCi]
    field_simp [hni.ne', hqpow_ne]

  have hp_div_nsub : Tendsto (fun i => p i / (n i - 2)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => 2 * (p i / n i)) atTop (𝓝 0) := by
      simpa using hp_div_n.const_mul 2
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hp_pos, hn_ge_four] with i hpi hni
      exact div_nonneg hpi.le (by linarith)
    · filter_upwards [hp_pos, hn_ge_four] with i hpi hni
      have hnpos : 0 < n i := by linarith
      have hnsubpos : 0 < n i - 2 := by linarith
      have hle : 1 / (n i - 2) ≤ 2 / n i := by
        rw [div_le_div_iff₀ hnsubpos hnpos]
        nlinarith
      calc
        p i / (n i - 2) = p i * (1 / (n i - 2)) := by ring_nf
        _ ≤ p i * (2 / n i) := mul_le_mul_of_nonneg_left hle hpi.le
        _ = 2 * (p i / n i) := by ring_nf

  have hp_div_nq : Tendsto (fun i => p i / (n i * q i)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => (1 / C) * (p i * q i)) atTop (𝓝 0) := by
      simpa using hpq0.const_mul (1 / C)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hp_pos, hn_pos] with i hpi hni
      exact div_nonneg hpi.le (mul_nonneg hni.le (hq_pos i).le)
    · filter_upwards [hnq_eq, hp_ge2, hn_pos] with i hEq hp2 hni
      have hqpos : 0 < q i := hq_pos i
      have hnqpos : 0 < n i * q i := mul_pos hni hqpos
      have hUge : p i ≤ p i * (p i - 1) := by
        have hpm1 : 1 ≤ p i - 1 := by linarith
        calc
          p i = p i * 1 := by ring_nf
          _ ≤ p i * (p i - 1) :=
            mul_le_mul_of_nonneg_left hpm1 (by linarith)
      have hpowle : (2 : ℝ) ^ (p i) ≤ (2 : ℝ) ^ (p i * (p i - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hUge
      have hnq_ge : C * (2 : ℝ) ^ (p i) ≤ n i * q i := by
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hpowle hCpos.le
      have hCpow_pos : 0 < C * (2 : ℝ) ^ (p i) :=
        mul_pos hCpos (Real.rpow_pos_of_pos (by norm_num) _)
      have hinv_le : (n i * q i)⁻¹ ≤ (C * (2 : ℝ) ^ (p i))⁻¹ :=
        inv_anti₀ hCpow_pos hnq_ge
      have hdiv_le : p i / (n i * q i) ≤ p i / (C * (2 : ℝ) ^ (p i)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_le (by linarith)
      have hq_inv : q i = ((2 : ℝ) ^ (p i))⁻¹ := by
        dsimp [q]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have heq : p i / (C * (2 : ℝ) ^ (p i)) = (1 / C) * (p i * q i) := by
        rw [hq_inv]
        field_simp [hCpos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p i)).ne']
      linarith

  have hdelta_bound : ∀ᶠ i in atTop,
      |r i - (1 + 1 / p i)| ≤ 1 / (n i * q i) := by
    filter_upwards [hkq, hn_pos] with i hki hni
    have hnqpos : 0 < n i * q i := mul_pos hni (hq_pos i)
    have h_eq : k i - n i * q i * (1 + 1 / p i) =
        (n i * q i) * (r i - (1 + 1 / p i)) := by
      dsimp [r]
      field_simp [hni.ne', (hq_pos i).ne']
    rw [h_eq, abs_mul, abs_of_pos hnqpos] at hki
    exact (le_div_iff₀ hnqpos).2 (by simpa [mul_comm] using hki)

  have hdelta : Tendsto (fun i => p i * (r i - (1 + 1 / p i))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun i => -(p i / (n i * q i))) atTop (𝓝 0) := by
      simpa using hp_div_nq.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hp_div_nq ?_ ?_
    · filter_upwards [hdelta_bound, hp_pos, hn_pos] with i hδ hpi hni
      have hnqpos : 0 < n i * q i := mul_pos hni (hq_pos i)
      have hδp : |p i * (r i - (1 + 1 / p i))| ≤ p i / (n i * q i) := by
        rw [abs_mul, abs_of_pos hpi]
        have := mul_le_mul_of_nonneg_left hδ hpi.le
        simpa [div_eq_mul_inv] using this
      exact (abs_le.mp hδp).1
    · filter_upwards [hdelta_bound, hp_pos, hn_pos] with i hδ hpi hni
      have hnqpos : 0 < n i * q i := mul_pos hni (hq_pos i)
      have hδp : |p i * (r i - (1 + 1 / p i))| ≤ p i / (n i * q i) := by
        rw [abs_mul, abs_of_pos hpi]
        have := mul_le_mul_of_nonneg_left hδ hpi.le
        simpa [div_eq_mul_inv] using this
      exact (abs_le.mp hδp).2

  have hp_r_sub_one : Tendsto (fun i => p i * (r i - 1)) atTop (𝓝 1) := by
    have hsum : Tendsto
        (fun i => p i * (r i - (1 + 1 / p i)) + 1) atTop (𝓝 1) := by
      have := hdelta.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using this
    refine hsum.congr' ?_
    filter_upwards [hp_pos] with i hpi
    field_simp [hpi.ne']
    ring_nf

  have hp_inv0 : Tendsto (fun i => (p i)⁻¹) atTop (𝓝 0) :=
    hp.inv_tendsto_atTop
  have hrm1 : Tendsto (fun i => r i - 1) atTop (𝓝 0) := by
    have hprod : Tendsto (fun i => (p i * (r i - 1)) * (p i)⁻¹) atTop (𝓝 0) := by
      simpa using hp_r_sub_one.mul hp_inv0
    refine hprod.congr' ?_
    filter_upwards [hp_pos] with i hpi
    field_simp [hpi.ne']
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := hrm1.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h
  have hr_pos : ∀ᶠ i in atTop, 0 < r i := hr.eventually (Ioi_mem_nhds zero_lt_one)

  have hk_div_n : Tendsto (fun i => k i / n i) atTop (𝓝 0) := by
    have hprod : Tendsto (fun i => r i * q i) atTop (𝓝 0) := by
      simpa using hr.mul hq_zero
    refine hprod.congr' ?_
    filter_upwards [hn_pos] with i hni
    dsimp [r]
    field_simp [hni.ne', (hq_pos i).ne']
  have hp_k_div_n : Tendsto (fun i => p i * (k i / n i)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun i => r i * (p i * q i)) atTop (𝓝 0) := by
      simpa using hr.mul hpq0
    refine hprod.congr' ?_
    filter_upwards [hn_pos] with i hni
    dsimp [r]
    field_simp [hni.ne', (hq_pos i).ne']
  have hk_atTop : Tendsto k atTop atTop := by
    have hr_gt_half : ∀ᶠ i in atTop, (1 / 2 : ℝ) < r i :=
      hr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    have hhalf_atTop : Tendsto (fun i => (1 / 2) * (n i * q i)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hnq_atTop
    refine tendsto_atTop_mono' atTop ?_ hhalf_atTop
    filter_upwards [hr_gt_half, hn_pos] with i hri hni
    have hnqpos : 0 < n i * q i := mul_pos hni (hq_pos i)
    have hk_eq : k i = r i * (n i * q i) := by
      dsimp [r]
      field_simp [hni.ne', (hq_pos i).ne']
    rw [hk_eq]
    exact mul_le_mul_of_nonneg_right (le_of_lt hri) hnqpos.le
  have hk_ge_three : ∀ᶠ i in atTop, 3 ≤ k i :=
    hk_atTop.eventually (eventually_ge_atTop 3)

  have hu_bound : ∀ᶠ i in atTop, u i ≤ 2 * k i / n i := by
    filter_upwards [hk_ge_three, hn_ge_four] with i hki hni
    have hnpos : 0 < n i := by linarith
    have hnsub : 0 < n i - 2 := by linarith
    dsimp [u]
    rw [div_le_div_iff₀ hnsub hnpos]
    nlinarith [mul_nonneg (show 0 ≤ k i by linarith) (show 0 ≤ n i - 4 by linarith)]
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => 2 * (k i / n i)) atTop (𝓝 0) := by
      simpa using hk_div_n.const_mul 2
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hk_ge_three, hn_ge_four] with i hki hni
      exact div_nonneg (by linarith) (by linarith)
    · filter_upwards [hu_bound] with i hi
      calc
        u i ≤ 2 * k i / n i := hi
        _ = 2 * (k i / n i) := by ring_nf
  have hs : Tendsto s atTop (𝓝 1) := by
    have h := hu0.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [s, add_comm] using h
  have hs_pos : ∀ᶠ i in atTop, 0 < s i := hs.eventually (Ioi_mem_nhds zero_lt_one)

  have hpu0 : Tendsto (fun i => p i * u i) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => 2 * (p i * (k i / n i))) atTop (𝓝 0) := by
      simpa using hp_k_div_n.const_mul 2
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hp_pos, hk_ge_three, hn_ge_four] with i hpi hki hni
      exact mul_nonneg hpi.le (div_nonneg (by linarith) (by linarith))
    · filter_upwards [hp_pos, hu_bound] with i hpi hi
      calc
        p i * u i ≤ p i * (2 * k i / n i) :=
          mul_le_mul_of_nonneg_left hi hpi.le
        _ = 2 * (p i * (k i / n i)) := by ring_nf
  have hp2u0 : Tendsto (fun i => p i ^ 2 * u i) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => 2 * (r i * (p i ^ 2 * q i))) atTop (𝓝 0) := by
      have h := (hr.mul hp2q0).const_mul 2
      simpa using h
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [hk_ge_three, hn_ge_four] with i hki hni
      exact mul_nonneg (sq_nonneg _) (div_nonneg (by linarith) (by linarith))
    · filter_upwards [hu_bound, hn_pos] with i hle_u hnpos
      calc
        p i ^ 2 * u i ≤ p i ^ 2 * (2 * k i / n i) :=
          mul_le_mul_of_nonneg_left hle_u (sq_nonneg _)
        _ = 2 * (r i * (p i ^ 2 * q i)) := by
          dsimp [r]
          field_simp [hnpos.ne', (hq_pos i).ne']

  have hp_logs0 : Tendsto (fun i => p i * Real.log (s i)) atTop (𝓝 0) := by
    have h := tendsto_mul_log_of_tendsto_mul_sub hp hs (by simpa [s] using hpu0)
    exact h
  have hp2_logs0 : Tendsto (fun i => p i ^ 2 * Real.log (s i)) atTop (𝓝 0) := by
    have h := tendsto_mul_log_of_tendsto_mul_sub hp_sq_atTop hs (by simpa [s] using hp2u0)
    exact h
  have hspow_one : Tendsto (fun i => s i ^ p i) atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun i => Real.exp (p i * Real.log (s i))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hp_logs0
      simpa [Function.comp_def] using h
    refine hexp0.congr' ?_
    filter_upwards [hs_pos] with i hsi
    rw [Real.rpow_def_of_pos hsi]
    congr 1
    ring_nf
  have hp_spow_sub : Tendsto (fun i => p i * (s i ^ p i - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hpz : Tendsto (fun i => p i * (p i * Real.log (s i))) atTop (𝓝 0) := by
      refine hp2_logs0.congr' ?_
      filter_upwards with i
      ring_nf
    have hz_abs : Tendsto (fun i => |p i * Real.log (s i)|) atTop (𝓝 0) := by
      simpa using hp_logs0.abs
    have hz_small : ∀ᶠ i in atTop, |p i * Real.log (s i)| ≤ 1 :=
      hz_abs.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hupper : Tendsto (fun i => 2 * |p i * (p i * Real.log (s i))|) atTop (𝓝 0) := by
      have h := hpz.abs.const_mul 2
      simpa using h
    refine squeeze_zero' ?_ ?_ hupper
    · exact Eventually.of_forall fun i => abs_nonneg _
    · filter_upwards [hp_pos, hs_pos, hz_small] with i hpi hsi hzi
      have h_exp_eq : s i ^ p i = Real.exp (p i * Real.log (s i)) := by
        rw [Real.rpow_def_of_pos hsi]
        congr 1
        ring_nf
      have hbound := Real.abs_exp_sub_one_le hzi
      change |p i * (s i ^ p i - 1)| ≤ 2 * |p i * (p i * Real.log (s i))|
      rw [h_exp_eq, abs_mul, abs_of_pos hpi]
      calc
        p i * |Real.exp (p i * Real.log (s i)) - 1|
            ≤ p i * (2 * |p i * Real.log (s i)|) :=
              mul_le_mul_of_nonneg_left hbound hpi.le
        _ = 2 * |p i * (p i * Real.log (s i))| := by
          have h1 : |p i * (p i * Real.log (s i))| =
              p i * |p i * Real.log (s i)| := by
            rw [abs_mul, abs_of_pos hpi]
          rw [h1]
          ring_nf

  have hA0 : Tendsto (fun i => p i * (aRatio i - 1)) atTop (𝓝 0) := by
    have hsecond : Tendsto (fun i => (p i * (k i / n i)) * s i ^ p i) atTop (𝓝 0) := by
      simpa using hp_k_div_n.mul hspow_one
    have hdiff : Tendsto
        (fun i => p i * (s i ^ p i - 1) - (p i * (k i / n i)) * s i ^ p i)
        atTop (𝓝 0) := by
      simpa using hp_spow_sub.sub hsecond
    refine hdiff.congr' ?_
    filter_upwards [hn_pos] with i hni
    dsimp [aRatio]
    field_simp [hni.ne']
    ring_nf
  have hR : Tendsto (fun i => p i * (rRatio i - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto
        (fun i => p i * (r i - 1) - p i / (n i * q i)) atTop (𝓝 1) := by
      simpa using hp_r_sub_one.sub hp_div_nq
    refine hsub.congr' ?_
    filter_upwards [hn_pos] with i hni
    have hnqne : n i * q i ≠ 0 := mul_ne_zero hni.ne' (hq_pos i).ne'
    dsimp [rRatio, r]
    field_simp [hnqne]
    ring_nf
  have hGap : Tendsto (fun i => p i * (rRatio i - aRatio i)) atTop (𝓝 1) := by
    have h : Tendsto
        (fun i => p i * (rRatio i - 1) - p i * (aRatio i - 1))
        atTop (𝓝 1) := by
      simpa using hR.sub hA0
    refine h.congr' ?_
    filter_upwards with i
    ring_nf

  have hp_logr : Tendsto (fun i => p i * Real.log (r i)) atTop (𝓝 1) :=
    tendsto_mul_log_of_tendsto_mul_sub hp hr hp_r_sub_one
  have hrpow : Tendsto (fun i => r i ^ p i) atTop (𝓝 (Real.exp 1)) := by
    have hexp := (Real.continuous_exp.tendsto 1).comp hp_logr
    refine hexp.congr' ?_
    filter_upwards [hr_pos] with i hri
    change Real.exp (p i * Real.log (r i)) = r i ^ p i
    rw [Real.rpow_def_of_pos hri, mul_comm]

  let bN : ℕ → ℝ := fun i => n i / (n i - 2)
  have hbN : Tendsto bN atTop (𝓝 1) := by
    have htwo_inv : Tendsto (fun i => 2 * (n i - 2)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_nsub.const_mul 2
    have hsum : Tendsto (fun i => 2 * (n i - 2)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using htwo_inv.add (tendsto_const_nhds (x := (1 : ℝ)))
    refine hsum.congr' ?_
    filter_upwards [hn_ge_four] with i hni
    have hnsub : n i - 2 ≠ 0 := by linarith
    dsimp [bN]
    field_simp [hnsub]
    ring_nf
  have hp_bN_sub : Tendsto (fun i => p i * (bN i - 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun i => 2 * (p i / (n i - 2))) atTop (𝓝 0) := by
      simpa using hp_div_nsub.const_mul 2
    refine h.congr' ?_
    filter_upwards [hn_ge_four] with i hni
    have hnsub : n i - 2 ≠ 0 := by linarith
    dsimp [bN]
    field_simp [hnsub]
    ring_nf
  have hp_logbN : Tendsto (fun i => p i * Real.log (bN i)) atTop (𝓝 0) :=
    tendsto_mul_log_of_tendsto_mul_sub hp hbN hp_bN_sub
  have hbNpow : Tendsto (fun i => bN i ^ p i) atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun i => Real.exp (p i * Real.log (bN i))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hp_logbN
      simpa [Function.comp_def] using h
    refine hexp0.congr' ?_
    filter_upwards [hn_ge_four] with i hni
    have hbpos : 0 < bN i := by
      dsimp [bN]
      exact div_pos (by linarith) (by linarith)
    rw [Real.rpow_def_of_pos hbpos, mul_comm]

  let T : ℕ → ℝ := fun i => n i * (k i / (n i - 2)) ^ (p i)
  let br : ℕ → ℝ := fun i =>
    ((n i - k i) / n i) * r i * (p i / (p i + 1)) +
      (1 / 2) * (k i / n i) * r i * p i

  have hp_add_one_atTop : Tendsto (fun i => p i + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 hp (b - 1)] with i hi
    linarith
  have hp_inv_add_one : Tendsto (fun i => (p i + 1)⁻¹) atTop (𝓝 0) :=
    hp_add_one_atTop.inv_tendsto_atTop
  have hp_div_padd : Tendsto (fun i => p i / (p i + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun i => 1 - (p i + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_inv_add_one
    refine h.congr' ?_
    filter_upwards [hp_pos] with i hpi
    have hp1 : p i + 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring_nf
  have h_nk_div_n : Tendsto (fun i => (n i - k i) / n i) atTop (𝓝 1) := by
    have h : Tendsto (fun i => 1 - k i / n i) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk_div_n
    refine h.congr' ?_
    filter_upwards [hn_pos] with i hni
    field_simp [hni.ne']
  have hbr1 : Tendsto
      (fun i => ((n i - k i) / n i) * r i * (p i / (p i + 1))) atTop (𝓝 1) := by
    have h := (h_nk_div_n.mul hr).mul hp_div_padd
    simpa using h
  have hbr2 : Tendsto
      (fun i => (1 / 2) * (k i / n i) * r i * p i) atTop (𝓝 0) := by
    have h0 : Tendsto (fun i => r i * (p i * (k i / n i))) atTop (𝓝 0) := by
      simpa using hr.mul hp_k_div_n
    have h : Tendsto (fun i => (2 : ℝ)⁻¹ * (r i * (p i * (k i / n i)))) atTop (𝓝 0) := by
      simpa using h0.const_mul (2 : ℝ)⁻¹
    refine h.congr' ?_
    filter_upwards with i
    ring_nf
  have hbr : Tendsto br atTop (𝓝 1) := by
    have h : Tendsto
        (fun i => ((n i - k i) / n i) * r i * (p i / (p i + 1)) +
          (1 / 2) * (k i / n i) * r i * p i) atTop (𝓝 1) := by
      simpa using hbr1.add hbr2
    refine h.congr' ?_
    filter_upwards with i
    dsimp [br]

  have hT_eq : ∀ᶠ i in atTop, T i = C * r i ^ p i * bN i ^ p i := by
    filter_upwards [hCq, hn_ge_four, hk0] with i hCi hni hki
    have hnpos : 0 < n i := by linarith
    have hnsubpos : 0 < n i - 2 := by linarith
    have hknonneg : 0 ≤ k i := hki.le
    have hqpos : 0 < q i := hq_pos i
    have hnqpos : 0 < n i * q i := mul_pos hnpos hqpos
    have hnsubne : n i - 2 ≠ 0 := hnsubpos.ne'
    have hnne : n i ≠ 0 := hnpos.ne'
    have hqne : q i ≠ 0 := hqpos.ne'
    have hqpowne : q i ^ p i ≠ 0 := (Real.rpow_pos_of_pos hqpos (p i)).ne'
    have hnpne : n i ^ p i ≠ 0 := (Real.rpow_pos_of_pos hnpos (p i)).ne'
    have hnsubpne : (n i - 2) ^ (p i) ≠ 0 :=
      (Real.rpow_pos_of_pos hnsubpos (p i)).ne'
    dsimp [T, r, bN]
    rw [← hCi]
    rw [Real.div_rpow hknonneg hnsubpos.le,
        Real.div_rpow hknonneg hnqpos.le,
        Real.mul_rpow hnpos.le hqpos.le,
        Real.div_rpow hnpos.le hnsubpos.le]
    field_simp [hnne, hnsubne, hqpowne, hnpne, hnsubpne, hnqpos.ne']
  have hT_tend : Tendsto T atTop (𝓝 (C * Real.exp 1)) := by
    have hbase : Tendsto (fun i => C * r i ^ p i * bN i ^ p i) atTop
        (𝓝 (C * Real.exp 1)) := by
      have h := (hrpow.const_mul C).mul hbNpow
      simpa using h
    refine hbase.congr' ?_
    filter_upwards [hT_eq] with i hi
    exact hi.symm
  have hB_eq : ∀ᶠ i in atTop, p i * bRatio i = T i * br i := by
    filter_upwards [hn_pos, hp_pos] with i hni hpi
    have hqne : q i ≠ 0 := (hq_pos i).ne'
    have hnqne : n i * q i ≠ 0 := mul_ne_zero hni.ne' hqne
    have hp1ne : p i + 1 ≠ 0 := by linarith
    dsimp [bRatio, B, T, br, r]
    field_simp [hni.ne', hnqne, hp1ne, hqne]
  have hB_tend : Tendsto (fun i => p i * bRatio i) atTop (𝓝 (C * Real.exp 1)) := by
    have h : Tendsto (fun i => T i * br i) atTop (𝓝 (C * Real.exp 1)) := by
      simpa using hT_tend.mul hbr
    refine h.congr' ?_
    filter_upwards [hB_eq] with i hi
    exact hi.symm

  have hCexp' : C * Real.exp 1 < 1 := by
    simpa [mul_comm] using hCexp
  let mid : ℝ := (1 + C * Real.exp 1) / 2
  have hL_lt_mid : C * Real.exp 1 < mid := by
    dsimp [mid]; linarith
  have hmid_lt_one : mid < 1 := by
    dsimp [mid]; linarith
  have hgap_gt : ∀ᶠ i in atTop, mid < p i * (rRatio i - aRatio i) :=
    hGap.eventually (Ioi_mem_nhds hmid_lt_one)
  have hB_lt : ∀ᶠ i in atTop, p i * bRatio i < mid :=
    hB_tend.eventually (Iio_mem_nhds hL_lt_mid)

  have hgoal : ∀ᶠ i in atTop,
      n i - k i + (n i - k i) * q i * (1 + u i) ^ p i + B i < n i - 1 := by
    filter_upwards [hgap_gt, hB_lt, hp_pos, hn_pos] with i hgap_i hB_i hpi hni
    have hB_lt_gap : p i * bRatio i < p i * (rRatio i - aRatio i) :=
      lt_trans hB_i hgap_i
    have hb_lt : bRatio i < rRatio i - aRatio i :=
      lt_of_mul_lt_mul_left hB_lt_gap hpi.le
    have hsum_lt : aRatio i + bRatio i < rRatio i := by linarith
    have hnqpos : 0 < n i * q i := mul_pos hni (hq_pos i)
    have hnqne : n i * q i ≠ 0 := hnqpos.ne'
    have hmul_lt : (aRatio i + bRatio i) * (n i * q i) <
        rRatio i * (n i * q i) :=
      mul_lt_mul_of_pos_right hsum_lt hnqpos
    have hA_eq : aRatio i * (n i * q i) = (n i - k i) * q i * s i ^ p i := by
      dsimp [aRatio]
      field_simp [hni.ne']
    have hB_eq2 : bRatio i * (n i * q i) = B i := by
      dsimp [bRatio]
      field_simp [hnqne, hni.ne', (hq_pos i).ne']
    have hR_eq2 : rRatio i * (n i * q i) = k i - 1 := by
      dsimp [rRatio]
      field_simp [hnqne, hni.ne', (hq_pos i).ne']
    rw [add_mul] at hmul_lt
    rw [hA_eq, hB_eq2, hR_eq2] at hmul_lt
    dsimp [s] at hmul_lt
    linarith
  simpa [q, u, B] using hgoal

end StarThreshold
