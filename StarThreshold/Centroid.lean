import StarThreshold.Midpoint
import StarThreshold.Medium
import StarThreshold.Short
import StarThreshold.Long
import StarThreshold.Window

/-! Combine the three finite branch counts and lift them to a whole centroid expansion. -/

open Real Filter Topology Finset
noncomputable section
namespace StarThreshold

lemma bounds_of_branch {n : ℕ} {V : Type*} [Fintype V] (T : Branch V) (m : T.Midpoints)
    {p : ℝ} (hp : 3 ≤ p) (hn : 2 < (n:ℝ)) (hb : (Fintype.card V : ℝ) ≤ (n:ℝ)/2)
    (h : T.shortCost n p + T.midCost m n p ≤ (Fintype.card V:ℝ)) :
    BranchBounds n p (Fintype.card V) (T.heavy n p).card (T.large n p).card
      (T.shortCost n p) (T.longCost n p) := by
  have hn0 : 0 < (n:ℝ) := by linarith
  have hs := T.short_bound hp hn hb
  have hH := card_le_univ (T.heavy n p)
  have hH' : ((T.heavy n p).card:ℝ) ≤ Fintype.card V := by exact_mod_cast hH
  have hbud : T.shortCost n p + T.longCost n p ≤ Fintype.card V := by
    exact (add_le_add le_rfl (T.long_le_mid m hn (by linarith) hb)).trans h
  have hD : T.longCost n p ≤ (T.heavy n p).card := by
    linarith [mul_nonneg (dyadic_pos p).le (sub_nonneg.mpr hH')]
  refine ⟨?_, hH', ?_, T.long_nonneg hn0 p, hbud, hs, ?_,
      T.medium_bound hp hn0 hb hD, ?_, T.long_bound hp hn hb _ rfl⟩
  · have ht := T.atLeastTwo
    exact_mod_cast ht
  · exact_mod_cast card_le_card (T.large_subset_heavy hp hn0)
  · intro hh
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.heavy n p).card by exact_mod_cast hh)
    have he := (mem_filter.mp hv).2.le.trans (T.size_le v)
    exact he
  · intro hh
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.large n p).card by exact_mod_cast hh)
    have he := (mem_filter.mp hv).2.le.trans (T.size_le v)
    exact he

/-- The bound holds uniformly over branch shapes and sizes. -/
theorem branch_wins {c : ℝ} (hc : c < logb 2 (exp 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (T : Branch V) (m : T.Midpoints),
      (Fintype.card V:ℝ) ≤ (n:ℝ)/2 →
      (Fintype.card V:ℝ) < T.shortCost n (probe c n) + T.midCost m n (probe c n) := by
  filter_upwards [(probe_grows c).eventually (exclude_branches (dyadic_gt hc)),
    (probe_grows c).eventually (eventually_ge_atTop 3), probe_identity c,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 2)] with n h hp he hn
  intro V _ T m hb
  by_contra! hbad
  exact h n (by linarith) he _ _ _ _ _ (bounds_of_branch T m hp hn hb hbad)

end StarThreshold
