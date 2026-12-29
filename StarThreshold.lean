import StarThreshold.Transition
import StarThreshold.Assemble
import StarThreshold.RowSum
import StarThreshold.Construction
import StarThreshold.BroomSum

/-!
# The second-order crossing window

`critical n` is defined from distances in finite simple graphs, as the infimum of
positive exponents for which a tree other than a star ties or beats the star.
-/

open Filter Topology Real
noncomputable section
namespace StarThreshold

lemma before_window {c : ℝ} (hc : c < logb 2 (exp 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ crossingSet n, probe c n < t := by
  filter_upwards [rows_win hc, eventually_ge_atTop 4,
    (probe_grows c).eventually (eventually_gt_atTop 0)] with n hw hn hp
  rintro t ⟨ht, G, hG, htie⟩
  obtain ⟨r, hr⟩ := rooted_exists hG.1
  have hs := (hw G r hG hr).trans_le (rows_le_score hG.1 hr.paths hp)
  by_contra! hle
  exact hs.not_ge ((score_antitone G hG.1.connected (by omega) ht.le hle).trans htie)

lemma after_window {c : ℝ} (hc : logb 2 (exp 1) < c) :
    ∀ᶠ n : ℕ in atTop, probe c n ∈ crossingSet n := by
  filter_upwards [winning_broom hc, (probe_grows c).eventually (eventually_gt_atTop 0)]
    with n hb hp
  obtain ⟨k, a, hk, ha, he, hw⟩ := hb
  obtain ⟨G, hG, hg⟩ := broom_exists hk ha he
  exact ⟨hp, G, hG, (broom_sum hk ha he hg hp).trans_le hw.le⟩

/-- For all sufficiently large orders the infimum is a genuine tie for the minimum. -/
theorem eventual_transition : ∀ᶠ n : ℕ in atTop, IsTransition n (critical n) := by
  let a := logb 2 (exp 1) - 1
  have ha : a < logb 2 (exp 1) := sub_lt_self _ zero_lt_one
  have hb : logb 2 (exp 1) < logb 2 (exp 1) + 1 := lt_add_one _
  filter_upwards [before_window ha, after_window hb, eventually_gt_atTop 2,
    (probe_grows a).eventually (eventually_gt_atTop 0)] with n hl hr hn hp
  have he : (crossingSet n).Nonempty := ⟨_,hr⟩
  exact transition_of_pos hn (hp.trans_le (le_csInf he fun t ht => (hl t ht).le)) he

/-- The first correction to the squared threshold, with no graph or asymptotic hypotheses. -/
theorem second_order :
    Tendsto (fun n : ℕ => (critical n)^2 - logb 2 n) atTop (𝓝 (logb 2 (exp 1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := logb 2 (exp 1) - ε/2
  let b := logb 2 (exp 1) + ε/2
  have ha : a < logb 2 (exp 1) := by unfold a; linarith
  have hb : logb 2 (exp 1) < b := by unfold b; linarith
  filter_upwards [before_window ha, after_window hb, probe_sq a, probe_sq b]
    with n hl hr hsa hsb
  have hleft : probe a n ≤ critical n := le_csInf ⟨_, hr⟩ fun t ht => (hl t ht).le
  have hright : critical n ≤ probe b n := csInf_le ⟨0, fun _ ht => ht.1.le⟩ hr
  have hpos : 0 ≤ probe a n := sqrt_nonneg _
  have ll := pow_le_pow_left₀ hpos hleft 2
  have rr := pow_le_pow_left₀ (hpos.trans hleft) hright 2
  rw [Real.dist_eq, abs_lt]
  unfold a at hsa
  unfold b at hsb
  constructor <;> linarith

/-- The leading term, also obtained in the 21 December Proof Ledger note. -/
theorem leading_term :
    Tendsto (fun n : ℕ => critical n / √(logb 2 n)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => logb 2 n) atTop atTop := by simpa using log_shift 0
  have h := ((second_order.div_atTop hlog).add_const 1).sqrt
  rw [zero_add, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventual_transition, hlog.eventually (eventually_gt_atTop 0)] with n ht hl
  rw [sub_div, div_self hl.ne', sub_add_cancel, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht.pos.le]

/-- Equivalent correction in the exponent rather than its square. -/
theorem first_correction :
    Tendsto (fun n : ℕ => √(logb 2 n) * (critical n - √(logb 2 n)))
      atTop (𝓝 (logb 2 (exp 1) / 2)) := by
  have hr := leading_term.add_const 1
  rw [one_add_one_eq_two] at hr
  have hlog : Tendsto (fun n : ℕ => logb 2 n) atTop atTop := by simpa using log_shift 0
  refine (second_order.div hr (by norm_num)).congr' ?_
  filter_upwards [eventual_transition, hlog.eventually (eventually_gt_atTop 0)] with n ht hl
  have ha := ht.pos
  have hs := Real.sqrt_pos.mpr hl
  change ((critical n)^2 - logb 2 n) / (critical n / √(logb 2 n) + 1) = _
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt hl.le]

end StarThreshold
