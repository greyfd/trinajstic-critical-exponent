import StarThreshold.Rows

/-! Path order and the strict distance classes of a comparable pair. -/

open Finset SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}

structure Rooted (G : SimpleGraph (Fin n)) (r : Fin n) : Prop where
  tree : G.IsTree
  centred : Centred G r
  split : ∀ {v z}, z ∈ below G r v → ∀ w, w ∈ below G r v ∨ w ∈ below G z v
  level : ∀ z i, i ≤ G.dist r z → z ∈ below G r (atDepth G r z i) ∧ G.dist r (atDepth G r z i) = i

@[simp] lemma mem_below {v z : Fin n} : z ∈ below G r v ↔ G.dist r v + G.dist v z = G.dist r z := by
  simp [below]

@[simp] lemma below_self (G : SimpleGraph (Fin n)) (r v : Fin n) : v ∈ below G r v := by simp

lemma below_depth {v z : Fin n} (h : z ∈ below G r v) : G.dist r v ≤ G.dist r z := by
  rw [mem_below] at h
  omega

namespace Rooted
variable (H : Rooted G r) {u v w x z : Fin n}
include H

lemma strict (hz : z ∈ below G r v) (hne : z ≠ v) : G.dist r v < G.dist r z := by
  have := H.tree.connected.pos_dist_of_ne hne.symm
  rw [mem_below] at hz
  omega

lemma nest (hv : v ∈ below G r u) : below G r v ⊆ below G r u := by
  intro z hz
  have h₁ : G.dist u z ≤ G.dist u v + G.dist v z := H.tree.connected.dist_triangle
  have h₂ : G.dist r z ≤ G.dist r u + G.dist u z := H.tree.connected.dist_triangle
  rw [mem_below] at hv hz ⊢
  omega

lemma compare (hv : z ∈ below G r v) (hw : z ∈ below G r w) :
    w ∈ below G r v ∨ v ∈ below G r w := by
  rcases H.split hv w with h|h
  · exact Or.inl h
  right
  rw [mem_below] at h hv hw ⊢
  rw [dist_comm (u := z) (v := v), dist_comm (u := z) (v := w), dist_comm (u := v) (v := w)] at h
  omega

lemma ordered (hv : z ∈ below G r v) (hw : z ∈ below G r w) (h : G.dist r v ≤ G.dist r w) :
    w ∈ below G r v := by
  rcases H.compare hv hw with he|he
  · exact he
  by_cases e : v = w
  · subst v; exact below_self _ _ _
  exact (not_lt_of_ge h (H.strict he e)).elim

lemma unique (hv : z ∈ below G r v) (hw : z ∈ below G r w) (h : G.dist r v = G.dist r w) :
    v = w := by
  by_contra he
  exact (H.strict (H.ordered hv hw h.le) (Ne.symm he)).ne h

lemma paths : PathsAtRoot G r := ⟨H.level, fun _ _ _ => H.unique⟩

lemma par (hv : v ≠ r) : v ∈ below G r (parent G r v) ∧
    G.dist r (parent G r v) + 1 = G.dist r v ∧ G.Adj (parent G r v) v := by
  have hpos := H.tree.connected.pos_dist_of_ne hv.symm
  obtain ⟨h1,h2⟩ := H.level v (G.dist r v-1) (Nat.sub_le _ _)
  refine ⟨h1, by unfold parent; omega, ?_⟩
  apply dist_eq_one_iff_adj.mp
  unfold parent
  rw [mem_below] at h1
  omega

/-- Outside a rooted subtree the edge to the parent is always a step closer. -/
lemma outside (hv : v ≠ r) (hw : w ∉ below G r v) :
    G.dist v w = G.dist (parent G r v) w + 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := H.par hv
  rcases H.split h₁ w with e|e
  · have hd := H.tree.dist_eq_dist_add_one_of_adj w h₃
    rw [dist_comm (u := w) (v := v), dist_comm (u := w) (v := parent G r v)] at hd
    rw [mem_below] at e hw
    omega
  rw [mem_below] at e
  have h := dist_eq_one_iff_adj.mpr h₃.symm
  omega

lemma step_exterior (hx : z ∈ below G r x) (hy : z ∈ below G r v)
    (hi : G.dist r x < G.dist r v) (hw : w ∉ below G r v) :
    G.dist x w + 2 ≤ G.dist x v + G.dist v w ∧ G.dist z w = G.dist z v + G.dist v w := by
  have hv : v ≠ r := by intro e; subst v; simp at hi
  obtain ⟨hp,hd,_⟩ := H.par hv
  have hxp := H.ordered hx (H.nest hp hy) (by omega)
  have hxv := H.ordered hx hy hi.le
  have hdw := H.outside hv hw
  have ht : G.dist x w ≤ G.dist x (parent G r v) + G.dist (parent G r v) w := H.tree.connected.dist_triangle
  have hzw := (H.split hy w).resolve_left hw
  rw [mem_below] at hxp hxv hzw
  omega

lemma step_interior (hx : z ∈ below G r x) (hv : z ∈ below G r v)
    (hi : G.dist r x ≤ G.dist r v) (hw : w ∈ below G r v) :
    G.dist x w = G.dist x v + G.dist v w ∧ G.dist z w ≤ G.dist z v + G.dist v w := by
  have hxv := H.ordered hx hv hi
  have hxw := H.nest hxv hw
  rw [mem_below] at hxv hxw hw
  exact ⟨by omega, H.tree.connected.dist_triangle⟩

/-- The two middle levels may be equal (odd distance) or consecutive (even distance). -/
lemma middle_sides (hx : z ∈ below G r x) (hu : z ∈ below G r u) (hv : z ∈ below G r v)
    (hi : G.dist r x < G.dist r z)
    (hu' : G.dist r u = (G.dist r x + G.dist r z + 1)/2)
    (hv' : G.dist r v = (G.dist r x + G.dist r z + 2)/2) :
    closer G x z = univ \ below G r u ∧ closer G z x = below G r v := by
  have dxu := H.ordered hx hu (by omega)
  have dxv := H.ordered hx hv (by omega)
  have dzu := mem_below.mp hu
  have dzv := mem_below.mp hv
  rw [dist_comm (u := u) (v := z)] at dzu
  rw [dist_comm (u := v) (v := z)] at dzv
  rw [mem_below] at dxu dxv
  constructor
  · ext w
    simp only [closer, mem_filter, mem_sdiff, mem_univ, true_and, dist_comm (u := w) (v := x),
      dist_comm (u := w) (v := z)]
    by_cases hw : w ∈ below G r u
    · have := H.step_interior hx hu (by omega) hw
      simp only [hw, not_true_eq_false, iff_false]
      omega
    · have := H.step_exterior hx hu (by omega) hw
      simp only [hw, not_false_eq_true, iff_true]
      omega
  · ext w
    simp only [closer, mem_filter, mem_univ, true_and, dist_comm (u := w) (v := x),
      dist_comm (u := w) (v := z)]
    by_cases hw : w ∈ below G r v
    · have := H.step_interior hx hv (by omega) hw
      simp only [hw, iff_true]
      omega
    · have := H.step_exterior hx hv (by omega) hw
      simp only [hw, iff_false]
      omega

lemma middle_ratio (hx : z ∈ below G r x) (hu : z ∈ below G r u) (hv : z ∈ below G r v)
    (hi : G.dist r x < G.dist r z)
    (hu' : G.dist r u = (G.dist r x + G.dist r z + 1)/2)
    (hv' : G.dist r v = (G.dist r x + G.dist r z + 2)/2) :
    ratio G x z = ((n:ℝ) - (below G r u).card - (below G r v).card) / ((n:ℝ)-2) := by
  obtain ⟨he,hf⟩ := H.middle_sides hx hu hv hi hu' hv'
  have hnu : u ≠ r := by intro e; subst u; rw [dist_self] at hu'; omega
  have hnv : v ≠ r := by intro e; subst v; rw [dist_self] at hv'; omega
  have hu2 := H.centred u hnu
  have hv2 := H.centred v hnv
  rw [ratio, he, hf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    Nat.cast_sub (by omega), abs_of_nonneg]
  exact sub_nonneg.mpr (le_sub_iff_add_le.mpr (by exact_mod_cast
    (show (below G r v).card + (below G r u).card ≤ n by omega)))

end Rooted
end StarThreshold
