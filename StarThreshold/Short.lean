import StarThreshold.Branch

open Finset Real
noncomputable section
namespace StarThreshold
namespace Branch

/-- Section 2 of `threshold.typ`: every light vertex contributes `1 + q`
to the short-pair sum, and each leaf supplies its own `q` through the
child edge of its parent. -/
theorem short_bound {V : Type*} [Fintype V] (T : Branch V) {n p : ℝ}
    (hp : 3 ≤ p) (hn : 2 < n) (hb : (Fintype.card V : ℝ) ≤ n / 2) :
    (1 + dyadic p) * ((Fintype.card V : ℝ) - (T.heavy n p).card) ≤
      T.shortCost n p := by
  classical
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have h4p : 0 < 4 * p := by positivity
  have h8p : 0 < 8 * p := by positivity
  let q : ℝ := dyadic p
  have hq_eq : q = (1 / 2 : ℝ) ^ p := by
    dsimp [q]; exact dyadic_eq p
  have hq_pos : 0 < q := by
    dsimp [q]; exact dyadic_pos p
  have hq_le : q ≤ 1 / 4 := by
    have h1 : q ≤ (1 / 2 : ℝ) ^ (3 : ℝ) := by
      rw [hq_eq]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
    have h2 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  have hsize_half : ∀ v : V, T.size v ≤ n / 2 := fun v => (T.size_le v).trans hb
  have hcoef_nonneg : 0 ≤ 1 - 1 / (4 * p) := by
    have h1 : 1 / (4 * p) ≤ 1 := by
      rw [div_le_iff₀ h4p]
      nlinarith
    linarith
  have hbase_ge : ∀ s : ℝ, s ≤ n / (8 * p) →
      (1 - 1 / (4 * p)) ≤ (n - 2 * s) / (n - 2) := by
    intro s hs
    have hs2 : 2 * s ≤ n / (4 * p) := by
      have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * (n / (8 * p)) = n / (4 * p) := by
        field_simp
        ring
      linarith
    have hnum : n * (1 - 1 / (4 * p)) ≤ n - 2 * s := by
      have heq : n - n / (4 * p) = n * (1 - 1 / (4 * p)) := by ring
      have : n - n / (4 * p) ≤ n - 2 * s := by linarith
      linarith
    rw [le_div_iff₀ hn2]
    calc
      (1 - 1 / (4 * p)) * (n - 2) ≤ (1 - 1 / (4 * p)) * n := by
        exact mul_le_mul_of_nonneg_left (by linarith) hcoef_nonneg
      _ = n * (1 - 1 / (4 * p)) := by ring
      _ ≤ n - 2 * s := hnum
  have hbern : (3 / 4 : ℝ) ≤ (1 - 1 / (4 * p)) ^ p := by
    have hs : -1 ≤ -(1 / (4 * p)) := by
      have h1 : 1 / (4 * p) ≤ 1 := by
        rw [div_le_iff₀ h4p]
        nlinarith
      linarith
    have h := one_add_mul_self_le_rpow_one_add (s := -(1 / (4 * p))) hs
      (p := p) (by linarith)
    have hl : (1 : ℝ) + p * (-(1 / (4 * p))) = 3 / 4 := by
      field_simp
      ring
    have hr : (1 : ℝ) + -(1 / (4 * p)) = 1 - 1 / (4 * p) := by ring
    rwa [hl, hr] at h
  have hE_ge : ∀ v : V, ¬ n / (8 * p) < T.size v →
      (3 / 4 : ℝ) ≤ ((n - 2 * T.size v) / (n - 2)) ^ p := by
    intro v hv
    have hs : T.size v ≤ n / (8 * p) := le_of_not_gt hv
    have h1 := Real.rpow_le_rpow hcoef_nonneg (hbase_ge _ hs) hp0.le
    exact hbern.trans h1
  have hC_ge : ∀ v w : V, w ∈ T.kids v → ¬ n / (8 * p) < T.size v →
      (3 / 4 : ℝ) ≤
        ((n - T.size v - T.size w) / (n - 2)) ^ p := by
    intro v w hw hv
    have hs : T.size v ≤ n / (8 * p) := le_of_not_gt hv
    have hwle : T.size w ≤ T.size v := T.size_mono (T.child hw)
    have hratio1 : (1 - 1 / (4 * p)) ≤ (n - 2 * T.size v) / (n - 2) :=
      hbase_ge _ hs
    have hnum_le : n - 2 * T.size v ≤ n - T.size v - T.size w := by linarith
    have hratio2 : (n - 2 * T.size v) / (n - 2) ≤
        (n - T.size v - T.size w) / (n - 2) := by
      exact div_le_div_of_nonneg_right hnum_le hn2.le
    have h1 := Real.rpow_le_rpow hcoef_nonneg (hratio1.trans hratio2) hp0.le
    exact hbern.trans h1
  have hsize_one : ∀ w : V, (T.sub w).card = 1 → T.size w = 1 := by
    intro w hw
    change ((T.sub w).card : ℝ) = 1
    exact_mod_cast hw
  have hleafE : ∀ w : V, (T.sub w).card = 1 →
      ((n - 2 * T.size w) / (n - 2)) ^ p = 1 := by
    intro w hw
    have hsw := hsize_one w hw
    have hnum : n - 2 * T.size w = n - 2 := by rw [hsw]; ring
    rw [hnum, div_self (ne_of_gt hn2), Real.one_rpow]
  have hleafC : ∀ v w : V, w ∈ T.kids v → (T.sub w).card = 1 →
      q ≤ ((n - T.size v - T.size w) / (n - 2)) ^ p := by
    intro v w _hw hwleaf
    have hsw := hsize_one w hwleaf
    have hsv : T.size v ≤ n / 2 := hsize_half v
    have hratio : (1 / 2 : ℝ) ≤ (n - T.size v - T.size w) / (n - 2) := by
      rw [le_div_iff₀ hn2]
      rw [hsw]
      linarith
    have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hratio hp0.le
    calc
      q = (1 / 2 : ℝ) ^ p := hq_eq
      _ ≤ _ := hpow
  have hkids_leaf : ∀ v : V, (T.sub v).card = 1 → T.kids v = ∅ := by
    intro v hv
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hpair : 1 < (T.sub v).card := by
      rw [Finset.one_lt_card]
      exact ⟨v, T.self v, w, T.child hw, (T.child_ne hw).symm⟩
    omega
  have hE_nonneg : ∀ v : V, 0 ≤ ((n - 2 * T.size v) / (n - 2)) ^ p := by
    intro v
    apply Real.rpow_nonneg
    apply div_nonneg
    · linarith [hsize_half v]
    · linarith
  have hC_nonneg : ∀ v w : V,
      0 ≤ ((n - T.size v - T.size w) / (n - 2)) ^ p := by
    intro v w
    apply Real.rpow_nonneg
    apply div_nonneg
    · linarith [hsize_half v, hsize_half w]
    · linarith
  let light : Finset V := univ.filter fun v => ¬ n / (8 * p) < T.size v
  let leafKids : V → Finset V := fun v =>
    (T.kids v).filter fun w => (T.sub w).card = 1
  let cost : V → ℝ := fun v =>
    ((n - 2 * T.size v) / (n - 2)) ^ p +
      ∑ w ∈ T.kids v, ((n - T.size v - T.size w) / (n - 2)) ^ p
  let base : V → ℝ := fun v =>
    if v ∈ light then (if (T.sub v).card = 1 then (1 : ℝ) else 1 + q) else 0
  let target : V → ℝ := fun v => base v + q * ((leafKids v).card : ℝ)
  have hshort : T.shortCost n p = ∑ v : V, cost v := by
    simp [Branch.shortCost, cost]
  have hmem_light : ∀ v : V, v ∈ light ↔ ¬ n / (8 * p) < T.size v := by
    intro v; simp [light]
  have hgroup : ∀ v : V, target v ≤ cost v := by
    intro v
    by_cases hvL : v ∈ light
    · have hv : ¬ n / (8 * p) < T.size v := (hmem_light v).mp hvL
      have hEv := hE_ge v hv
      by_cases hleaf : (T.sub v).card = 1
      · have hkids := hkids_leaf v hleaf
        have hcost_eq : cost v = 1 := by
          have hsum0 : (∑ w ∈ T.kids v,
              ((n - T.size v - T.size w) / (n - 2)) ^ p) = 0 := by
            simp [hkids]
          simp [cost, hleafE v hleaf, hsum0]
        have hleaf0 : leafKids v = ∅ := by
          simp [leafKids, hkids]
        have ht0 : ((leafKids v).card : ℝ) = 0 := by simp [hleaf0]
        have htarget_eq : target v = 1 := by
          simp [target, base, hvL, hleaf, ht0]
        rw [htarget_eq, hcost_eq]
      · have hcard_gt : 1 < (T.sub v).card := by
          have hpos : 0 < (T.sub v).card := Finset.card_pos.mpr ⟨v, T.self v⟩
          omega
        have hkids_nonempty : (T.kids v).Nonempty := T.hasChild v hcard_gt
        have hk1 : (1 : ℝ) ≤ ((T.kids v).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hkids_nonempty
        have hsum_ge : (3 / 4 : ℝ) * ((T.kids v).card : ℝ) ≤
            ∑ w ∈ T.kids v,
              ((n - T.size v - T.size w) / (n - 2)) ^ p := by
          calc
            (3 / 4 : ℝ) * ((T.kids v).card : ℝ) =
                ∑ w ∈ T.kids v, (3 / 4 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              ring
            _ ≤ _ := Finset.sum_le_sum fun w hw => hC_ge v w hw hv
        have hcost_ge : (3 / 4 : ℝ) * (1 + ((T.kids v).card : ℝ)) ≤
            cost v := by
          have hadd := add_le_add hEv hsum_ge
          calc
            (3 / 4 : ℝ) * (1 + ((T.kids v).card : ℝ)) =
                (3 / 4 : ℝ) + (3 / 4 : ℝ) * ((T.kids v).card : ℝ) := by ring
            _ ≤ ((n - 2 * T.size v) / (n - 2)) ^ p +
                ∑ w ∈ T.kids v,
                  ((n - T.size v - T.size w) / (n - 2)) ^ p := hadd
            _ = cost v := rfl
        have hleafKids_le : ((leafKids v).card : ℝ) ≤
            ((T.kids v).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have htarget_eq : target v = 1 + q + q * ((leafKids v).card : ℝ) := by
          simp [target, base, hvL, hleaf]
        rw [htarget_eq]
        have hineq : 1 + q + q * ((leafKids v).card : ℝ) ≤
            (3 / 4 : ℝ) * (1 + ((T.kids v).card : ℝ)) := by
          nlinarith [hq_le, hq_pos, hk1, hleafKids_le]
        linarith
    · have hv : n / (8 * p) < T.size v := by
        by_contra h
        exact hvL ((hmem_light v).mpr h)
      have hbase0 : base v = 0 := by simp [base, hvL]
      have htarget_eq : target v = q * ((leafKids v).card : ℝ) := by
        simp [target, hbase0]
      rw [htarget_eq]
      have hfil : ∑ w ∈ leafKids v, q ≤
          ∑ w ∈ T.kids v,
            ((n - T.size v - T.size w) / (n - 2)) ^ p := by
        calc
          ∑ w ∈ leafKids v, q ≤
              ∑ w ∈ leafKids v,
                ((n - T.size v - T.size w) / (n - 2)) ^ p := by
            apply Finset.sum_le_sum
            intro w hw
            have hmem := Finset.mem_filter.mp hw
            exact hleafC v w hmem.1 hmem.2
          _ ≤ ∑ w ∈ T.kids v,
                ((n - T.size v - T.size w) / (n - 2)) ^ p := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
            intro w _ _
            exact hC_nonneg v w
      have hqsum : q * ((leafKids v).card : ℝ) = ∑ w ∈ leafKids v, q := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      have hsum_le_cost : (∑ w ∈ T.kids v,
            ((n - T.size v - T.size w) / (n - 2)) ^ p) ≤ cost v := by
        have hEvn := hE_nonneg v
        dsimp [cost]
        linarith
      rw [hqsum]
      linarith
  have hshort_sum : ∑ v : V, target v ≤ T.shortCost n p := by
    calc
      ∑ v : V, target v ≤ ∑ v : V, cost v :=
        Finset.sum_le_sum fun v _ => hgroup v
      _ = T.shortCost n p := hshort.symm
  let leaves : Finset V := univ.filter fun w => (T.sub w).card = 1
  let lightLeaves : Finset V := light.filter fun w => (T.sub w).card = 1
  let lightNonleaf : Finset V := light.filter fun w => ¬ (T.sub w).card = 1
  have hleaves_sub : leaves ⊆ univ.biUnion leafKids := by
    intro w hw
    have hw' : (T.sub w).card = 1 := by simpa [leaves] using hw
    rw [Finset.mem_biUnion]
    obtain ⟨v, hv⟩ := T.leafParent w hw'
    refine ⟨v, Finset.mem_univ v, ?_⟩
    simp [leafKids, hv, hw']
  have hleafBoundNat : leaves.card ≤ ∑ v : V, (leafKids v).card := by
    calc
      leaves.card ≤ (univ.biUnion leafKids).card := Finset.card_le_card hleaves_sub
      _ ≤ ∑ v ∈ (univ : Finset V), (leafKids v).card := Finset.card_biUnion_le
      _ = ∑ v : V, (leafKids v).card := by simp
  have hleafBound : (leaves.card : ℝ) ≤
      ∑ v : V, ((leafKids v).card : ℝ) := by
    exact_mod_cast hleafBoundNat
  have hsubLL : lightLeaves ⊆ leaves := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    simp [leaves, hw']
  have hlight_le_leaves : (lightLeaves.card : ℝ) ≤ (leaves.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubLL
  have hlightpart : lightLeaves.card + lightNonleaf.card = light.card := by
    simpa [lightLeaves, lightNonleaf] using
      (Finset.card_filter_add_card_filter_not (s := light)
        (p := fun v : V => (T.sub v).card = 1))
  have hlight_leaves_nat : light.card ≤ lightNonleaf.card + leaves.card := by
    have hLL := hsubLL
    have hcard := Finset.card_le_card hLL
    omega
  have hlight_leaves : (light.card : ℝ) ≤
      (lightNonleaf.card : ℝ) + (leaves.card : ℝ) := by
    exact_mod_cast hlight_leaves_nat
  have hbase_sum :
      (∑ v : V, base v) = (light.card : ℝ) + q * (lightNonleaf.card : ℝ) := by
    calc
      (∑ v : V, base v) =
          ∑ v ∈ light, (if (T.sub v).card = 1 then (1 : ℝ) else 1 + q) := by
        dsimp [base]
        rw [Finset.sum_ite_mem_eq light
          (fun v : V => if (T.sub v).card = 1 then (1 : ℝ) else 1 + q)]
      _ = ∑ v ∈ light, ((1 : ℝ) +
            if (T.sub v).card = 1 then 0 else q) := by
        apply Finset.sum_congr rfl
        intro v _
        split_ifs <;> ring
      _ = ∑ v ∈ light, (1 : ℝ) +
          ∑ v ∈ light, (if (T.sub v).card = 1 then (0 : ℝ) else q) := by
        rw [Finset.sum_add_distrib]
      _ = (light.card : ℝ) + q * (lightNonleaf.card : ℝ) := by
        congr 1
        · simp
        · have hfilter : (∑ v ∈ light,
              (if (T.sub v).card = 1 then (0 : ℝ) else q)) =
              ∑ v ∈ lightNonleaf, q := by
            calc
              ∑ v ∈ light, (if (T.sub v).card = 1 then (0 : ℝ) else q)
                = ∑ v ∈ light,
                    (if ¬ (T.sub v).card = 1 then q else 0) := by
                  apply Finset.sum_congr rfl
                  intro v _
                  by_cases h : (T.sub v).card = 1 <;> simp [h]
              _ = ∑ v ∈ light.filter
                    (fun v : V => ¬ (T.sub v).card = 1), q :=
                  (Finset.sum_filter (s := light)
                    (p := fun v : V => ¬ (T.sub v).card = 1)
                    (f := fun _ : V => q)).symm
              _ = ∑ v ∈ lightNonleaf, q := rfl
          rw [hfilter, Finset.sum_const, nsmul_eq_mul]
          ring
  have htarget_sum :
      (∑ v : V, target v) = (∑ v : V, base v) +
        q * (∑ v : V, ((leafKids v).card : ℝ)) := by
    have h : (∑ v : V, target v) =
        (∑ v : V, base v) +
          ∑ v : V, q * ((leafKids v).card : ℝ) := by
      simp [target, Finset.sum_add_distrib]
    rw [h, Finset.mul_sum]
  have hfinal : (1 + q) * (light.card : ℝ) ≤ ∑ v : V, target v := by
    rw [htarget_sum, hbase_sum]
    have hq_sum : q * (leaves.card : ℝ) ≤
        q * (∑ v : V, ((leafKids v).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hleafBound hq_pos.le
    have hq_light : q * (light.card : ℝ) ≤
        q * ((lightNonleaf.card : ℝ) + (leaves.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hlight_leaves hq_pos.le
    nlinarith
  have hsplit : (T.heavy n p).card + light.card = Fintype.card V := by
    simpa [Branch.heavy, light] using
      (Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
        (p := fun v : V => n / (8 * p) < T.size v))
  have hbminus : (Fintype.card V : ℝ) - (T.heavy n p).card =
      (light.card : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hsplit
    push_cast at this
    linarith
  have hmain : (1 + q) * ((Fintype.card V : ℝ) - (T.heavy n p).card) ≤
      T.shortCost n p := by
    rw [hbminus]
    exact hfinal.trans hshort_sum
  simpa [q] using hmain

end Branch
end StarThreshold
