import StarThreshold

/-!
Standalone audit: the statement below uses only Mathlib notation and definitions.
The index is not normalized. Each pair is counted once, and tied vertices on a
bisector are counted on neither side. Run with `lake env lean Verify.lean`.
-/

open Filter Topology Real Finset

/-- The threshold stated directly in terms of graph distances. -/
theorem distance_statement :
    Tendsto (fun n : ℕ =>
      (sInf {p : ℝ | 0 < p ∧ ∃ G : SimpleGraph (Fin n),
        G.IsTree ∧ (¬ ∃ r, ∀ v, v ≠ r → G.Adj r v) ∧
          (∑ u : Fin n, ∑ v ∈ univ.filter (u < ·),
            |((univ.filter fun w => G.dist w u < G.dist w v).card : ℝ) -
                (univ.filter fun w => G.dist w v < G.dist w u).card| ^ p)
            ≤ ((n:ℝ)-1) * ((n:ℝ)-2)^p})^2 - logb 2 n)
      atTop (𝓝 (logb 2 (exp 1))) := by
  refine StarThreshold.second_order.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with n hn
  have hd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  unfold StarThreshold.critical
  apply congrArg (fun a : Set ℝ => (sInf a)^2 - logb 2 n)
  ext p
  simp only [StarThreshold.crossingSet, Set.mem_setOf_eq, StarThreshold.nonstar,
    StarThreshold.score_eq_div hn, div_le_iff₀ (Real.rpow_pos_of_pos hd p), and_assoc]
  rfl

-- Check transitive dependencies, rather than relying on a visual inspection of the log.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for result in [``distance_statement, ``StarThreshold.star_index,
      ``StarThreshold.eventual_transition, ``StarThreshold.IsTransition.eq_critical,
      ``StarThreshold.second_order, ``StarThreshold.leading_term,
      ``StarThreshold.first_correction] do
    let deps ← Lean.collectAxioms result
    Lean.logInfo m!"{result} depends on axioms: {deps}"
    for dep in deps do
      unless allowed.contains dep do
        throwError "Unexpected axiom {dep} in {result}"
