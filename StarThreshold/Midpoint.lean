import StarThreshold.Branch

/-! Passage from the tree midpoint formula to the lower estimate used for long pairs. -/

open Finset Real
noncomputable section
namespace StarThreshold.Branch
variable {V : Type*} [Fintype V] (T : Branch V)

/-- At odd distances take the deeper vertex of the middle edge twice.
At even distances take the midpoint and its child toward the deeper endpoint.
In each case the depths sum to the sum of endpoint depths plus one. -/
structure Midpoints where
  left : V → V → V
  right : V → V → V
  first : ∀ v z, z ∈ T.far v → left v z ∈ T.sub v
  second : ∀ v z, z ∈ T.far v → right v z ∈ T.sub v
  depth_sum : ∀ v z, z ∈ T.far v →
    T.depth (left v z) + T.depth (right v z) = T.depth v + T.depth z + 1

/-- Exact contribution of ancestor pairs internal to the branch at distance ≥ 3,
written using Lemma 3 of Pacheco, Ponciano and Dantas. -/
def midCost (m : T.Midpoints) (n p : ℝ) :=
  ∑ v : V, ∑ z ∈ T.far v, ((n - T.size (m.left v z) - T.size (m.right v z))/(n-2))^p

theorem capacity (v : V) : T.size v + T.depth v ≤ (Fintype.card V:ℝ) + 1 := by
  classical
  let f (i : ℕ) : V := if hi : i ∈ Ico 1 (T.depth v) then
    (T.above v i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le).choose else v
  have hf (i : ℕ) (hi : i ∈ Ico 1 (T.depth v)) : T.depth (f i) = i := by
    dsimp [f]
    rw [dif_pos hi]
    exact (T.above v i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le).choose_spec.2
  have hc : (Ico 1 (T.depth v)).card ≤ (univ \ T.sub v).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, fun hv => ?_⟩
      have := T.depth_mono hv
      rw [hf i hi] at this
      exact (mem_Ico.mp hi).2.not_ge this
    · intro i hi j hj e
      rw [← hf i hi, ← hf j hj, e]
  rw [Nat.card_Ico, card_sdiff_of_subset (subset_univ _), card_univ] at hc
  have hle := card_le_univ (T.sub v)
  have h : (T.sub v).card + T.depth v ≤ Fintype.card V + 1 := by omega
  unfold size
  exact_mod_cast h

theorem long_le_mid (m : T.Midpoints) {n p : ℝ} (hn : 2 < n) (hp : 0 < p)
    (hb : (Fintype.card V:ℝ) ≤ n / 2) : T.longCost n p ≤ T.midCost m n p := by
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro z hz
  have hi : (T.depth (m.left v z):ℝ) + T.depth (m.right v z) =
      (T.depth v:ℝ) + T.depth z + 1 := by exact_mod_cast m.depth_sum v z hz
  have h1 := T.size_mono (m.first v z hz)
  have h2 := T.size_mono (m.second v z hz)
  have h3 := T.capacity (m.left v z)
  have h4 := T.capacity (m.right v z)
  have h0 : 0 ≤ n - 2 * T.size v := by linarith [T.size_le v]
  have hmax : max (n - 2*T.size v) ((T.depth v:ℝ) + T.depth z - 1) ≤
      n - T.size (m.left v z) - T.size (m.right v z) := max_le (by linarith) (by linarith)
  have hm : 0 ≤ max (n - 2*T.size v) ((T.depth v:ℝ) + T.depth z - 1) := le_max_of_le_left h0
  exact Real.rpow_le_rpow (div_nonneg hm (by linarith))
    (div_le_div₀ (hm.trans hmax) hmax (by linarith) (by linarith)) hp.le

end StarThreshold.Branch
