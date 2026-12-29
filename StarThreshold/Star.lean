import StarThreshold.Index

/-! The normalized score of any star is exactly n−1. -/
open Finset SimpleGraph Real
noncomputable section
namespace StarThreshold
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r u v : Fin n}

private lemma leaf_dist (ht : G.IsTree) (hub : ∀ w, w ≠ r → G.Adj r w)
    (hu : u ≠ r) (hv : v ≠ r) (hne : u ≠ v) : G.dist u v = 2 := by
  have h := ht.dist_eq_dist_add_one_of_adj u (hub v hv)
  have h1 := dist_eq_one_iff_adj.mpr (hub u hu).symm
  have h2 := ht.connected.pos_dist_of_ne hne
  omega

private lemma leaf_closer (ht : G.IsTree) (hub : ∀ w, w ≠ r → G.Adj r w)
    (hu : u ≠ r) (hne : u ≠ v) : closer G u v = {u} := by
  ext w
  simp only [closer, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro hw
    by_contra he
    by_cases hr : w = r
    · subst w
      rw [dist_eq_one_iff_adj.mpr (hub u hu)] at hw
      by_cases hv : v = r
      · subst v; simp at hw
      rw [dist_eq_one_iff_adj.mpr (hub v hv)] at hw
      omega
    rw [leaf_dist ht hub hr hu he] at hw
    by_cases hv : v = r
    · subst v; rw [dist_eq_one_iff_adj.mpr (hub w hr).symm] at hw; omega
    by_cases h : w = v
    · subst v; simp at hw
    rw [leaf_dist ht hub hr hv h] at hw
    omega
  · rintro rfl
    rw [dist_self]
    exact ht.connected.pos_dist_of_ne hne

private lemma hub_ratio (hn : 2 < n) (ht : G.IsTree) (hub : ∀ w, w ≠ r → G.Adj r w)
    (hv : v ≠ r) : ratio G r v = 1 := by
  have he : closer G r v = univ.erase v := by
    ext w
    simp only [closer, mem_filter, mem_erase, mem_univ, true_and, and_true]
    constructor
    · rintro h rfl
      simp at h
    · intro h
      by_cases hw : w = r
      · subst w; rw [dist_self]; exact ht.connected.pos_dist_of_ne hv.symm
      rw [dist_eq_one_iff_adj.mpr (hub w hw).symm, leaf_dist ht hub hw hv h]
      decide
  have hd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  rw [ratio, he, leaf_closer ht hub hv hv, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, card_singleton, Nat.cast_sub (by omega), Nat.cast_one,
    show (n:ℝ)-1-1 = (n:ℝ)-2 by ring, abs_of_pos hd, div_self hd.ne']

theorem star_score (hn : 2 < n) (ht : G.IsTree) (hub : ∀ w, w ≠ r → G.Adj r w)
    {p : ℝ} (hp : 0 < p) : score G p = (n:ℝ)-1 := by
  have he (a b : Fin n) (hab : a < b) : (ratio G a b)^p =
      (if a = r then (1:ℝ) else 0) + (if b = r then 1 else 0) := by
    by_cases ha : a = r
    · subst a
      rw [hub_ratio hn ht hub (ne_of_gt hab), if_pos rfl, if_neg (ne_of_gt hab), one_rpow, add_zero]
    by_cases hb : b = r
    · subst b
      have hs : ratio G a r = ratio G r a := by unfold ratio; rw [abs_sub_comm]
      rw [hs, hub_ratio hn ht hub ha, if_pos rfl, if_neg ha, one_rpow, zero_add]
    rw [ratio, leaf_closer ht hub ha hab.ne, leaf_closer ht hub hb hab.ne', card_singleton, card_singleton,
      sub_self, abs_zero, zero_div, zero_rpow hp.ne', if_neg ha, if_neg hb, add_zero]
  have hcard : (univ.filter (r < ·)).card + (univ.filter (· < r)).card = n-1 := by
    rw [← card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro a ha hb; exact (mem_filter.mp ha).2.not_gt (mem_filter.mp hb).2)]
    have hs : univ.filter (r < ·) ∪ univ.filter (· < r) = univ.erase r := by
      ext a; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]; omega
    rw [hs, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  calc
    _ = ∑ a : Fin n, ∑ b ∈ univ.filter (a < ·),
          ((if a = r then (1:ℝ) else 0) + (if b = r then 1 else 0)) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b hb => he a b (mem_filter.mp hb).2
    _ = (↑(univ.filter (r < ·)).card:ℝ) + (univ.filter (· < r)).card := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, if_true, mem_filter, true_and, sum_boole]
    _ = _ := by rw [← Nat.cast_add, hcard, Nat.cast_sub (by omega), Nat.cast_one]

end StarThreshold
