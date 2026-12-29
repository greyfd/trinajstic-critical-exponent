import StarThreshold.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# From the first crossing to the minimizer transition

Finiteness and continuity give a tie whenever the crossing set is nonempty
and its infimum is positive. A pair whose contribution changed before the
tie ensures strict loss for every exponent above it.
-/

open Finset SimpleGraph Real Filter Topology
noncomputable section
namespace StarThreshold
variable {n : ℕ} {G : SimpleGraph (Fin n)} {p : ℝ}

/-- General Trinajstić index, before dividing by the common positive factor. -/
def index (G : SimpleGraph (Fin n)) (p : ℝ) :=
  ∑ u : Fin n, ∑ v ∈ univ.filter (u < ·),
    |((closer G u v).card:ℝ) - (closer G v u).card| ^ p

lemma score_eq_div (hn : 2 < n) (G : SimpleGraph (Fin n)) (p : ℝ) :
    score G p = index G p / ((n:ℝ)-2)^p := by
  have hd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  simp only [score, ratio, index, Real.div_rpow (abs_nonneg _) hd.le]
  simp only [div_eq_mul_inv, sum_mul]

lemma star_index (hn : 2 < n) (ht : G.IsTree) {r : Fin n} (hub : ∀ w, w ≠ r → G.Adj r w)
    (hp : 0 < p) : index G p = ((n:ℝ)-1) * ((n:ℝ)-2)^p := by
  have hd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  exact (div_eq_iff (Real.rpow_pos_of_pos hd p).ne').mp
    ((score_eq_div hn G p).symm.trans (star_score hn ht hub hp))

/-- Below `a` the star wins strictly. At `a` it ties for the minimum.
Above `a` some non-star has strictly smaller score. -/
structure IsTransition (n : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  below : ∀ p : ℝ, 0 < p → p < a → ∀ G : SimpleGraph (Fin n), nonstar G → (n:ℝ)-1 < score G p
  minimum : ∀ G : SimpleGraph (Fin n), nonstar G → (n:ℝ)-1 ≤ score G a
  tie : ∃ G : SimpleGraph (Fin n), nonstar G ∧ score G a = (n:ℝ)-1
  above : ∀ p : ℝ, a < p → ∃ G : SimpleGraph (Fin n), nonstar G ∧ score G p < (n:ℝ)-1

lemma IsTransition.eq_critical {a : ℝ} (ha : IsTransition n a) : a = critical n := by
  obtain ⟨G,hg,he⟩ := ha.tie
  have hm : a ∈ crossingSet n := ⟨ha.pos,G,hg,he.le⟩
  refine le_antisymm (le_csInf ⟨a,hm⟩ ?_) (csInf_le ⟨0, fun _ ht => ht.1.le⟩ hm)
  rintro t ⟨ht,T,hT,hle⟩
  exact le_of_not_gt fun h => (ha.below t ht h T hT).not_ge hle

private lemma continuous_score (G : SimpleGraph (Fin n)) (hp : 0 < p) :
    ContinuousAt (score G) p := by
  unfold ContinuousAt score
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    (Real.continuousAt_const_rpow' hp.ne').tendsto

private lemma strict_after_drop (hn : 2 < n) (hg : G.Connected) {q t : ℝ}
    (hq : 0 < q) (hp : 0 < p) (ht : p < t) (hdrop : score G p < score G q) :
    score G t < score G p := by
  have weak (u v : Fin n) (hv : v ∈ univ.filter (u < ·)) : (ratio G u v)^t ≤ (ratio G u v)^p := by
    have h := ratio_bounds G hg hn (mem_filter.mp hv).2.ne
    exact Real.rpow_le_rpow_of_exponent_ge' h.1 h.2 hp.le ht.le
  obtain ⟨u,hu,hrow⟩ := exists_lt_of_sum_lt hdrop
  obtain ⟨v,hv,hpair⟩ := exists_lt_of_sum_lt hrow
  have h := ratio_bounds G hg hn (mem_filter.mp hv).2.ne
  have h0 : 0 < ratio G u v := h.1.lt_of_ne (by
    intro he
    rw [← he, zero_rpow hp.ne', zero_rpow hq.ne'] at hpair
    exact lt_irrefl _ hpair)
  have h1 : ratio G u v < 1 := h.2.lt_of_ne (by
    intro he
    rw [he, one_rpow, one_rpow] at hpair
    exact lt_irrefl _ hpair)
  exact sum_lt_sum (fun x _ => sum_le_sum (weak x))
    ⟨u,hu,sum_lt_sum (weak u) ⟨v,hv,Real.rpow_lt_rpow_of_exponent_gt h0 h1 ht⟩⟩

theorem transition_of_pos (hn : 2 < n) (hc : 0 < critical n) (hne : (crossingSet n).Nonempty) :
    IsTransition n (critical n) := by
  have hb : BddBelow (crossingSet n) := ⟨0, fun _ h => h.1.le⟩
  have below (t : ℝ) (ht : 0 < t) (hlt : t < critical n) (G : SimpleGraph (Fin n)) (hg : nonstar G) :
      (n:ℝ)-1 < score G t := by
    by_contra! h
    exact hlt.not_ge (csInf_le hb ⟨ht,G,hg,h⟩)
  have minimum (G : SimpleGraph (Fin n)) (hg : nonstar G) : (n:ℝ)-1 ≤ score G (critical n) := by
    by_contra! hlt
    have hs := (continuous_score G hc).tendsto.eventually_lt tendsto_const_nhds hlt
    have hl : ∀ᶠ t in 𝓝[<] (critical n), t < critical n := self_mem_nhdsWithin
    obtain ⟨t,ht,hpos,hbad⟩ := (hl.and (((eventually_gt_nhds hc).and hs).filter_mono nhdsWithin_le_nhds)).exists
    exact (below t hpos ht G hg).not_ge hbad.le
  have tie : ∃ G : SimpleGraph (Fin n), nonstar G ∧ score G (critical n) = (n:ℝ)-1 := by
    by_contra! h
    have hnear : ∀ᶠ t in 𝓝 (critical n), ∀ G : SimpleGraph (Fin n), nonstar G → (n:ℝ)-1 < score G t := by
      apply eventually_all.mpr
      intro G
      by_cases hg : nonstar G
      · have hlt := (minimum G hg).lt_of_ne (Ne.symm (h G hg))
        exact (tendsto_const_nhds.eventually_lt (continuous_score G hc).tendsto hlt).mono
          (fun _ ht _ => ht)
      · exact Eventually.of_forall fun _ he => (hg he).elim
    have hf := mem_closure_iff_frequently.mp (csInf_mem_closure hne hb)
    obtain ⟨t, ⟨_,G,hg,hle⟩, hall⟩ := (hf.and_eventually hnear).exists
    exact (hall G hg).not_ge hle
  refine ⟨hc, below, minimum, tie, ?_⟩
  intro t ht
  obtain ⟨G,hg,he⟩ := tie
  have hdrop := he.trans_lt (below _ (half_pos hc) (half_lt_self hc) G hg)
  exact ⟨G,hg,(strict_after_drop hn hg.1.connected (half_pos hc) hc ht hdrop).trans_eq he⟩

end StarThreshold
