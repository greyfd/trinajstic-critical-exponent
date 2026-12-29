import StarThreshold.Centroid
import StarThreshold.Restrict
import StarThreshold.Paths

/-! Decompose the rows into branches of the actual graph. -/

open Finset Real Filter Topology SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}

lemma rooted_exists (ht : G.IsTree) : ∃ r, Rooted G r := by
  obtain ⟨r, hc⟩ := tree_centroid ht
  exact ⟨r, ht, hc, fun h => tree_split ht h, atDepth_spec ht r⟩

namespace Rooted
variable (H : Rooted G r)
include H

lemma singleton_row {v : Fin n} (hn : 2 < n) (hv : G.dist r v = 1)
    (hone : (below G r v).card = 1) (p : ℝ) : 1 ≤ row G r v p := by
  have hne : v ≠ r := by intro e; subst v; simp at hv
  have hd : 0 < (n:ℝ) - 2 := sub_pos.mpr (by exact_mod_cast hn)
  have hratio (a b : Fin n) : 0 ≤ ratio G a b := div_nonneg (abs_nonneg _) hd.le
  unfold row
  rw [H.edge_ratio hne, hone, Nat.cast_one, mul_one, div_self hd.ne', one_rpow]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => rpow_nonneg (hratio _ _) _)) (sum_nonneg fun _ _ => rpow_nonneg (hratio _ _) _)

lemma root_sum (f : Fin n → ℝ) :
    (∑ x ∈ univ.filter (fun x => G.dist r x = 1), ∑ z ∈ below G r x, f z) =
      ∑ z ∈ univ.erase r, f z := by
  have hm : ∀ z ∈ univ.erase r, atDepth G r z 1 ∈ univ.filter (fun x => G.dist r x = 1) := by
    intro z hz
    have hd := H.tree.connected.pos_dist_of_ne (Ne.symm (mem_erase.mp hz).1)
    exact mem_filter.mpr ⟨mem_univ _, (H.level z 1 hd).2⟩
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to hm f)
  apply sum_congr rfl
  intro x hx
  have hd := (mem_filter.mp hx).2
  suffices he : below G r x = (univ.erase r).filter (fun z => atDepth G r z 1 = x) by rw [he]
  ext z
  constructor
  · intro hz
    have h₀ : 1 ≤ G.dist r z := hd ▸ below_depth hz
    have hne : z ≠ r := by intro e; rw [e,dist_self] at h₀; omega
    obtain ⟨hu,he⟩ := H.level z 1 h₀
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,mem_univ _⟩, H.unique hu hz (he.trans hd.symm)⟩
  · intro hz
    obtain ⟨he,hx'⟩ := mem_filter.mp hz
    rw [← hx']
    exact (H.level z 1 (H.tree.connected.pos_dist_of_ne (Ne.symm (mem_erase.mp he).1))).1

lemma substantial (hg : nonstar G) :
    ∃ x, G.dist r x = 1 ∧ 2 ≤ (below G r x).card := by
  by_contra! h
  apply hg.2
  refine ⟨r, fun v hv => ?_⟩
  have hpos := H.tree.connected.pos_dist_of_ne hv.symm
  obtain ⟨hz,hd⟩ := H.level v 1 hpos
  have he : atDepth G r v 1 = v := by
    by_contra he
    have h1 := one_lt_card.mpr ⟨_, below_self _ _ _, v, hz, he⟩
    exact (h _ hd).not_ge h1
  rw [he] at hd
  exact dist_eq_one_iff_adj.mp hd

end Rooted

/-- Strict lower bound on the selected pairs. At least one branch has two vertices. -/
theorem rows_win {c : ℝ} (hc : c < logb 2 (exp 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (r : Fin n), nonstar G → Rooted G r →
      (n:ℝ)-1 < ∑ z ∈ univ.erase r, row G r z (probe c n) := by
  filter_upwards [branch_wins hc, eventually_gt_atTop 2] with n h hn
  intro G r hg H
  have strong (x : Fin n) (hx : G.dist r x = 1) (hb : 2 ≤ (below G r x).card) :
      ((below G r x).card:ℝ) < ∑ z ∈ below G r x, row G r z (probe c n) := by
    have hne : x ≠ r := by intro e; subst x; simp at hx
    have hs : (Fintype.card ↥(below G r x):ℝ) ≤ (n:ℝ)/2 := by
      rw [Fintype.card_coe, le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
      exact_mod_cast H.centred x hne
    have hw := h _ (H.restrict hx hb) (H.midpoints hx hb) hs
    rwa [Fintype.card_coe, H.branch_sum hx hb] at hw
  have he : (n:ℝ)-1 = ∑ z ∈ univ.erase r, (1:ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  rw [he, ← H.root_sum, ← H.root_sum (fun z => row G r z (probe c n))]
  apply sum_lt_sum
  · intro x hx
    have hd := (mem_filter.mp hx).2
    rw [sum_const, nsmul_eq_mul, mul_one]
    by_cases hb : 2 ≤ (below G r x).card
    · exact (strong x hd hb).le
    have hpos : 0 < (below G r x).card := card_pos.mpr ⟨x,below_self _ _ _⟩
    have hone : (below G r x).card = 1 := by omega
    rw [hone, Nat.cast_one]
    obtain ⟨v,hv⟩ := card_eq_one.mp hone
    have heq := below_self G r x
    rw [hv, mem_singleton] at heq
    rw [hv, sum_singleton, ← heq]
    exact H.singleton_row hn hd hone _
  · obtain ⟨x,hx,hb⟩ := H.substantial hg
    refine ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩, ?_⟩
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact strong x hx hb

end StarThreshold
