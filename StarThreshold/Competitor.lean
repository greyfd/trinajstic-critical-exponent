import StarThreshold.Broom
import StarThreshold.Sums
import StarThreshold.Window

/-! Exact balanced double-broom score, the power-sum bound and its sign in the window. -/

open Real Filter Topology Finset
noncomputable section
namespace StarThreshold

def pathPairs (k : ℕ) (p : ℝ) :=
  ∑ j ∈ range k, ∑ i ∈ range j, |(k:ℝ) - 1 - i - j|^p

/-- `k` path vertices (indexed from zero), `(n-k)/2` leaves at each end.
The four terms are leaf edges, distance-two leaf pairs with a path vertex,
more distant leaf-to-path pairs, and pairs of path vertices. -/
def broomScore (n k : ℕ) (p : ℝ) : ℝ :=
  let m := (n:ℝ) - k
  m + m * (((n:ℝ)+k-4) / (2*((n:ℝ)-2)))^p +
    (m * (∑ t ∈ Ico 1 (k-1), (t:ℝ)^p) + pathPairs k p) / ((n:ℝ)-2)^p

lemma path_bound (k : ℕ) {p : ℝ} (hp : 0 < p) :
    pathPairs k p ≤ (k:ℝ)^2 / 2 * (k:ℝ)^p := by
  have hs : (∑ j ∈ range k, (j:ℝ)) * 2 ≤ (k:ℝ)^2 := by
    have h : (∑ j ∈ range k, j) * 2 ≤ k^2 := by
      rw [sum_range_id_mul_two, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [← Nat.cast_sum]
    exact_mod_cast h
  calc
    _ ≤ ∑ j ∈ range k, ∑ _i ∈ range j, (k:ℝ)^p := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro i hi
      have hi' : (i:ℝ) < j := by exact_mod_cast mem_range.mp hi
      have hj' : (j:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = (∑ j ∈ range k, (j:ℝ)) * (k:ℝ)^p := by simp [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma broom_bound {n k : ℕ} {p : ℝ} (hp : 0 < p) (hn : 2 < (n:ℝ)) (hk : 3 ≤ k) (hkn : k ≤ n) :
    broomScore n k p ≤
      (n:ℝ) - k + ((n:ℝ)-k) * dyadic p * (1+((k:ℝ)-2)/((n:ℝ)-2))^p +
      (((n:ℝ)-k)*k/(p+1) + (k:ℝ)^2/2) * ((k:ℝ)/((n:ℝ)-2))^p := by
  have hd : 0 < (n:ℝ)-2 := by linarith
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hkn)
  have ht : (∑ t ∈ Ico 1 (k-1), (t:ℝ)^p) ≤ (k:ℝ)^(p+1)/(p+1) := by
    calc
      _ ≤ ∑ t ∈ Ico 0 k, (t:ℝ)^p := by
        apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        exact Ico_subset_Ico (Nat.zero_le _) (Nat.sub_le _ _)
      _ ≤ _ := by
        simpa only [Nat.cast_zero, Real.zero_rpow (by positivity : p + 1 ≠ 0), sub_zero] using
          sum_rpow_le_integral 0 k (Nat.zero_le _) p hp
  have hw : (((n:ℝ)+k-4) / (2*((n:ℝ)-2)))^p = dyadic p * (1+((k:ℝ)-2)/((n:ℝ)-2))^p := by
    have ha : 0 ≤ 1+((k:ℝ)-2)/((n:ℝ)-2) := add_nonneg zero_le_one (div_nonneg (by linarith) hd.le)
    rw [dyadic_eq, ← Real.mul_rpow (by norm_num) ha]
    congr 1
    field_simp
    ring
  unfold broomScore
  simp only [hw, ← mul_assoc]
  apply add_le_add le_rfl
  calc
    _ ≤ (((n:ℝ)-k) * ((k:ℝ)^(p+1)/(p+1)) + (k:ℝ)^2/2 * (k:ℝ)^p) / ((n:ℝ)-2)^p :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ht hm) (path_bound k hp))
        (by positivity)
    _ = _ := by
      rw [Real.rpow_add_one (by positivity), Real.div_rpow (by positivity) hd.le]
      ring

/-- A valid integer broom beats the star for every sufficiently large order. -/
theorem winning_broom {c : ℝ} (hc : logb 2 (exp 1) < c) :
    ∀ᶠ n : ℕ in atTop, ∃ k a : ℕ, 3 ≤ k ∧ 1 ≤ a ∧ k + 2*a = n ∧
      broomScore n k (probe c n) < (n:ℝ)-1 := by
  have hn2 : ∀ᶠ n : ℕ in atTop, 2 < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop _)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (pathSize c n : ℝ) := by
    filter_upwards [rounding c] with n h
    exact_mod_cast (show 0 < pathSize c n by omega)
  have h := broom_eventual_bound (probe c) Nat.cast (fun n => (pathSize c n:ℝ))
    (probe_grows c) hn2 hpos (dyadic_pos c) (dyadic_lt hc) (probe_identity c)
    ((rounding c).mono fun _ hh => hh.2.2.2)
  filter_upwards [rounding c, h, hn2, (probe_grows c).eventually (eventually_gt_atTop 0)]
    with n hr hwin hn hp
  exact ⟨pathSize c n, leaves c n, hr.1, hr.2.1, hr.2.2.1,
    (broom_bound hp hn hr.1 (by omega)).trans_lt hwin⟩

end StarThreshold
