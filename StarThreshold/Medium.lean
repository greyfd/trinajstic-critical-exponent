import StarThreshold.Branch

/-! Count incidences (v,z) with z in the subtree of a heavy but not large v. -/

open Finset Real
noncomputable section
namespace StarThreshold.Branch
variable {V : Type*} [Fintype V] (T : Branch V) {n p : ℝ}

/-- For any set of ancestors, each endpoint can be close to at most three of them. -/
lemma near_incidence_bound (M : Finset V) :
    (∑ v ∈ M, ∑ _z ∈ (T.sub v).filter (fun z => T.depth z < T.depth v + 3), (1:ℝ)) ≤
    3 * Fintype.card V := by
  classical
  let near (z : V) := M.filter fun v => z ∈ T.sub v ∧ T.depth z < T.depth v + 3
  have hcard (z : V) : (near z).card ≤ 3 := by
    suffices (near z).card ≤ (range 3).card by simpa using this
    apply card_le_card_of_injOn (fun v => T.depth z - T.depth v)
    · intro v hv
      have hd := (mem_filter.mp hv).2.2
      exact mem_range.mpr (show T.depth z - T.depth v < 3 by omega)
    · intro u hu v hv he
      have h₁ := (mem_filter.mp hu).2.1
      have h₂ := (mem_filter.mp hv).2.1
      have := T.depth_mono h₁
      have := T.depth_mono h₂
      apply T.depth_inj h₁ h₂
      change T.depth z - T.depth u = T.depth z - T.depth v at he
      omega
  calc
    _ = ∑ z : V, ∑ _v ∈ near z, (1:ℝ) := by
      apply sum_comm' (f := fun _ _ => (1:ℝ))
      simp [near]
    _ ≤ ∑ _z : V, (3:ℝ) := by
      apply sum_le_sum
      intro z _
      simpa using (show ((near z).card:ℝ) ≤ 3 by exact_mod_cast hcard z)
    _ = _ := by simp [mul_comm]

lemma large_subset_heavy (hp : 3 ≤ p) (hn : 0 < n) : T.large n p ⊆ T.heavy n p := by
  have hp0 : 0 < p := by linarith
  have h1 : 1 / p^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h2 : n/(8*p) ≤ n/4 := by gcongr; linarith
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _, h2.trans_lt (lt_of_le_of_lt ?_ (mem_filter.mp hv).2)⟩
  unfold cutoff
  nlinarith [mul_le_mul_of_nonneg_right h1 hn.le]

lemma medium_weight (hp : 3 ≤ p) (hn : 0 < n) {v : V} (hv : v ∉ T.large n p) (z : V) :
    1 ≤ p^(2*p) * T.weight n p v z := by
  have hp0 : 0 < p := by linarith
  have h1 : T.size v ≤ (1 - 1/p^2)*n/2 := not_lt.mp fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h2 : 1/p^2 ≤ max (n - 2*T.size v) ((T.depth v : ℝ) + T.depth z - 1)/n := by
    rw [le_div_iff₀ hn]
    apply le_max_of_le_left
    linarith
  calc
    (1:ℝ) = p^(2*p) * (1/p^2)^p := by
      rw [Real.rpow_mul hp0.le, rpow_two, ← Real.mul_rpow (by positivity) (by positivity),
        mul_one_div, div_self (by positivity), Real.one_rpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 hp0.le) (by positivity)

/-- Equation (4). This is a double count, not a deduction from the desired growth rate. -/
theorem medium_bound (hp : 3 ≤ p) (hn : 0 < n) (hb : (Fintype.card V : ℝ) ≤ n / 2)
    (hD : T.longCost n p ≤ (T.heavy n p).card) :
    ((T.heavy n p).card : ℝ) - (T.large n p).card ≤
      24*p + (8*p/n)*p^(2*p)*(T.heavy n p).card := by
  classical
  have hp0 : 0 < p := by linarith
  let M := T.heavy n p \ T.large n p
  have hc : (M.card:ℝ) = ((T.heavy n p).card : ℝ) - (T.large n p).card := by
    have hs := T.large_subset_heavy hp hn
    rw [← Nat.cast_sub (card_le_card hs), ← card_sdiff_of_subset hs]
  have hfar : (∑ v ∈ M, ∑ _z ∈ T.far v, (1:ℝ)) ≤ p^(2*p)*(T.heavy n p).card := by
    calc
      _ ≤ ∑ v ∈ M, ∑ z ∈ T.far v, p^(2*p) * T.weight n p v z :=
        sum_le_sum fun _ hv => sum_le_sum fun z _ => T.medium_weight hp hn (mem_sdiff.mp hv).2 z
      _ = p^(2*p) * ∑ v ∈ M, ∑ z ∈ T.far v, T.weight n p v z := by simp_rw [mul_sum]
      _ ≤ p^(2*p) * T.longCost n p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_univ_sum_of_nonneg fun v => sum_nonneg fun z _ => T.weight_nonneg hn p v z
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have htotal : (M.card:ℝ) * (n/(8*p)) ≤ 3*n + p^(2*p)*(T.heavy n p).card := by
    calc
      _ = ∑ _v ∈ M, n/(8*p) := by simp
      _ ≤ ∑ v ∈ M, T.size v := sum_le_sum fun _ hv =>
        (mem_filter.mp (mem_sdiff.mp hv).1).2.le
      _ = (∑ v ∈ M, ∑ _z ∈ (T.sub v).filter (fun z => T.depth z < T.depth v + 3), (1:ℝ)) +
          ∑ v ∈ M, ∑ _z ∈ T.far v, (1:ℝ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro v _
        have he := sum_filter_add_sum_filter_not (T.sub v) (fun z => T.depth z < T.depth v + 3)
          (fun _ => (1:ℝ))
        simpa only [not_lt, far, size, sum_const, nsmul_eq_mul, mul_one] using he.symm
      _ ≤ _ := add_le_add ((T.near_incidence_bound M).trans (by linarith)) hfar
  rw [← hc]
  have e := mul_le_mul_of_nonneg_left htotal (show 0 ≤ 8*p/n by positivity)
  rw [← mul_assoc, mul_comm (8*p/n) (M.card:ℝ), mul_assoc (M.card:ℝ),
    show 8*p/n * (n/(8*p)) = 1 by field_simp, mul_one, mul_add,
    show 8*p/n * (3*n) = 24*p by field_simp; ring] at e
  linarith

end StarThreshold.Branch
