import StarThreshold.Rows

open Finset SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n)

private lemma ratio_comm (u v : Fin n) : ratio G u v = ratio G v u := by
  unfold ratio closer
  rw [abs_sub_comm]

private lemma parent_dist (hr : PathsAtRoot G r)
    {v : Fin n} (_hv : v ≠ r) : G.dist r (parent G r v) = G.dist r v - 1 := by
  have hi : G.dist r v - 1 ≤ G.dist r v := Nat.sub_le _ _
  exact (hr.1 v (G.dist r v - 1) hi).2

private lemma parent_dist_add_one (ht : G.IsTree) (hr : PathsAtRoot G r)
    {v : Fin n} (hv : v ≠ r) : G.dist r (parent G r v) + 1 = G.dist r v := by
  have hp := parent_dist G r hr hv
  have hpos : 0 < G.dist r v := ht.connected.pos_dist_of_ne (Ne.symm hv)
  omega

private def edgePairs : Finset (Fin n × Fin n) :=
  (univ.erase r).image fun v => (parent G r v, v)

private def childPairs : Finset (Fin n × Fin n) :=
  ((univ.erase r).sigma fun v => children G r v).image fun x =>
    (parent G r x.1, x.2)

private def distantPairs : Finset (Fin n × Fin n) :=
  ((univ.erase r).sigma fun v => distant G r v).image fun x => (x.1, x.2)

private def rowPairs : Finset (Fin n × Fin n) :=
  edgePairs G r ∪ childPairs G r ∪ distantPairs G r

private lemma mem_children {v z : Fin n} :
    z ∈ children G r v ↔ z ∈ below G r v ∧ G.dist r z = G.dist r v + 1 := by
  simp [children]

private lemma mem_distant {v z : Fin n} :
    z ∈ distant G r v ↔ z ∈ below G r v ∧ G.dist r v + 3 ≤ G.dist r z := by
  simp [distant]

private lemma edgePairs_gap (ht : G.IsTree) (hr : PathsAtRoot G r)
    {a b : Fin n} (h : (a, b) ∈ edgePairs G r) :
    G.dist r b = G.dist r a + 1 := by
  simp only [edgePairs, mem_image, mem_erase, mem_univ, and_true] at h
  rcases h with ⟨v, hv, hpair⟩
  obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
  have hg := parent_dist_add_one G r ht hr hv
  rw [← hb, ← ha]
  exact hg.symm

private lemma childPairs_gap (ht : G.IsTree) (hr : PathsAtRoot G r)
    {a b : Fin n} (h : (a, b) ∈ childPairs G r) :
    G.dist r b = G.dist r a + 2 := by
  simp only [childPairs, mem_image, mem_sigma, mem_erase, mem_univ, and_true] at h
  rcases h with ⟨⟨v, z⟩, ⟨hv, hzmem⟩, hpair⟩
  obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
  have hz := (mem_children G r).mp hzmem
  have hg := parent_dist_add_one G r ht hr hv
  rw [← hb, ← ha]
  omega

private lemma distantPairs_gap {a b : Fin n}
    (h : (a, b) ∈ distantPairs G r) :
    G.dist r a + 3 ≤ G.dist r b := by
  simp only [distantPairs, mem_image, mem_sigma, mem_erase, mem_univ, and_true] at h
  rcases h with ⟨⟨v, z⟩, ⟨hv, hzmem⟩, hpair⟩
  obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
  have hz := (mem_distant G r).mp hzmem
  rw [← ha, ← hb]
  exact hz.2

private lemma childPairs_inj (ht : G.IsTree) (hr : PathsAtRoot G r)
    {x y : Σ _ : Fin n, Fin n}
    (hx : x ∈ (univ.erase r).sigma fun v => children G r v)
    (hy : y ∈ (univ.erase r).sigma fun v => children G r v)
    (hmap : (parent G r x.1, x.2) = (parent G r y.1, y.2)) : x = y := by
  rcases x with ⟨v, z⟩
  rcases y with ⟨w, u⟩
  dsimp only at hmap
  simp only [mem_sigma, mem_erase, mem_univ, and_true] at hx hy
  obtain ⟨hvw, hzu⟩ := Prod.mk.inj hmap
  have hzv : z ∈ below G r v := ((mem_children G r).mp hx.2).1
  have hzu_b : z ∈ below G r w := by
    have hu : u ∈ below G r w := ((mem_children G r).mp hy.2).1
    simpa [hzu] using hu
  have hdv : G.dist r v = G.dist r w := by
    have hvpos : 0 < G.dist r v := ht.connected.pos_dist_of_ne (Ne.symm hx.1)
    have hwpos : 0 < G.dist r w := ht.connected.pos_dist_of_ne (Ne.symm hy.1)
    have hpv := parent_dist G r hr hx.1
    have hpw := parent_dist G r hr hy.1
    have hdsub : G.dist r v - 1 = G.dist r w - 1 := by
      calc
        G.dist r v - 1 = G.dist r (parent G r v) := hpv.symm
        _ = G.dist r (parent G r w) := by rw [hvw]
        _ = G.dist r w - 1 := hpw
    omega
  have hvw_eq : v = w := hr.2 v w z hzv hzu_b hdv
  subst w
  subst u
  rfl

private lemma ratio_pair_canon (a b : Fin n) (p : ℝ) :
    (ratio G a b)^p = (ratio G (min a b) (max a b))^p := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, ratio_comm G a b]

private lemma canon_inj_of_dist_lt {a b c d : Fin n}
    (hab : G.dist r a < G.dist r b) (hcd : G.dist r c < G.dist r d)
    (h : (min a b, max a b) = (min c d, max c d)) :
    a = c ∧ b = d := by
  have habne : a ≠ b := by
    intro he
    rw [he] at hab
    exact lt_irrefl _ hab
  have hcdne : c ≠ d := by
    intro he
    rw [he] at hcd
    exact lt_irrefl _ hcd
  rcases lt_or_gt_of_ne habne with hablt | habgt
  · rcases lt_or_gt_of_ne hcdne with hcdlt | hcdgt
    · simp only [min_eq_left (le_of_lt hablt), max_eq_right (le_of_lt hablt),
        min_eq_left (le_of_lt hcdlt), max_eq_right (le_of_lt hcdlt)] at h
      exact Prod.mk.inj h
    · simp only [min_eq_left (le_of_lt hablt), max_eq_right (le_of_lt hablt),
        min_eq_right (le_of_lt hcdgt), max_eq_left (le_of_lt hcdgt)] at h
      obtain ⟨had, hbc⟩ := Prod.mk.inj h
      have : G.dist r d < G.dist r c := by simpa [had, hbc] using hab
      exact False.elim ((lt_asymm this) hcd)
  · rcases lt_or_gt_of_ne hcdne with hcdlt | hcdgt
    · simp only [min_eq_right (le_of_lt habgt), max_eq_left (le_of_lt habgt),
        min_eq_left (le_of_lt hcdlt), max_eq_right (le_of_lt hcdlt)] at h
      obtain ⟨hbc, had⟩ := Prod.mk.inj h
      have : G.dist r d < G.dist r c := by simpa [had, hbc] using hab
      exact False.elim ((lt_asymm this) hcd)
    · simp only [min_eq_right (le_of_lt habgt), max_eq_left (le_of_lt habgt),
        min_eq_right (le_of_lt hcdgt), max_eq_left (le_of_lt hcdgt)] at h
      obtain ⟨hbd, hac⟩ := Prod.mk.inj h
      exact ⟨hac, hbd⟩

private lemma dist_lt_of_mem_rowPairs (ht : G.IsTree) (hr : PathsAtRoot G r)
    {a b : Fin n} (h : (a, b) ∈ rowPairs G r) :
    G.dist r a < G.dist r b := by
  simp only [rowPairs, mem_union] at h
  rcases h with (h | h) | h
  · have hg := edgePairs_gap G r ht hr h
    omega
  · have hg := childPairs_gap G r ht hr h
    omega
  · have hg := distantPairs_gap G r h
    omega

private lemma edge_child_disjoint (ht : G.IsTree) (hr : PathsAtRoot G r) :
    Disjoint (edgePairs G r) (childPairs G r) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h₁ h₂
  have hg₁ := edgePairs_gap G r ht hr h₁
  have hg₂ := childPairs_gap G r ht hr h₂
  omega

private lemma edge_distant_disjoint (ht : G.IsTree) (hr : PathsAtRoot G r) :
    Disjoint (edgePairs G r) (distantPairs G r) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h₁ h₂
  have hg₁ := edgePairs_gap G r ht hr h₁
  have hg₂ := distantPairs_gap G r h₂
  omega

private lemma child_distant_disjoint (ht : G.IsTree) (hr : PathsAtRoot G r) :
    Disjoint (childPairs G r) (distantPairs G r) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h₁ h₂
  have hg₁ := childPairs_gap G r ht hr h₁
  have hg₂ := distantPairs_gap G r h₂
  omega

private lemma sum_target_eq_score (p : ℝ) :
    (∑ x ∈ (univ : Finset (Fin n × Fin n)).filter (fun x => x.1 < x.2),
      (ratio G x.1 x.2)^p) = score G p := by
  classical
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp [score, Finset.sum_filter]

theorem rows_le_score {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n}
    (ht : G.IsTree) (hr : PathsAtRoot G r) {p : ℝ} (hp : 0 < p) :
    (∑ v ∈ Finset.univ.erase r, row G r v p) ≤ score G p := by
  classical
  let f : Fin n × Fin n → ℝ := fun x => (ratio G x.1 x.2)^p
  let SA := edgePairs G r
  let SB := childPairs G r
  let SC := distantPairs G r
  let S := SA ∪ SB ∪ SC
  let g : Fin n × Fin n → Fin n × Fin n := fun x => (min x.1 x.2, max x.1 x.2)
  let T : Finset (Fin n × Fin n) :=
    (univ : Finset (Fin n × Fin n)).filter fun x => x.1 < x.2
  have hA : (∑ v ∈ univ.erase r, (ratio G (parent G r v) v)^p) = ∑ x ∈ SA, f x := by
    dsimp [SA, edgePairs]
    refine (Finset.sum_image (f := f) (g := fun v => (parent G r v, v)) ?_).symm
    intro v hv w hw h
    exact congrArg Prod.snd h
  have hB : (∑ v ∈ univ.erase r, ∑ z ∈ children G r v,
      (ratio G (parent G r v) z)^p) = ∑ x ∈ SB, f x := by
    have hsigma : (∑ v ∈ univ.erase r, ∑ z ∈ children G r v,
        (ratio G (parent G r v) z)^p) =
        ∑ x ∈ (univ.erase r).sigma (fun v => children G r v),
          f (parent G r x.1, x.2) := by
      rw [Finset.sum_sigma]
    rw [hsigma]
    dsimp [SB, childPairs]
    refine (Finset.sum_image (f := f)
      (g := fun x : Σ _ : Fin n, Fin n => (parent G r x.1, x.2)) ?_).symm
    intro x hx y hy hmap
    exact childPairs_inj G r ht hr hx hy hmap
  have hC : (∑ v ∈ univ.erase r, ∑ z ∈ distant G r v,
      (ratio G v z)^p) = ∑ x ∈ SC, f x := by
    have hsigma : (∑ v ∈ univ.erase r, ∑ z ∈ distant G r v,
        (ratio G v z)^p) =
        ∑ x ∈ (univ.erase r).sigma (fun v => distant G r v),
          f (x.1, x.2) := by
      rw [Finset.sum_sigma]
    rw [hsigma]
    dsimp [SC, distantPairs]
    refine (Finset.sum_image (f := f)
      (g := fun x : Σ _ : Fin n, Fin n => (x.1, x.2)) ?_).symm
    rintro ⟨v, z⟩ hx ⟨w, u⟩ hy h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hLHS : (∑ v ∈ univ.erase r, row G r v p) =
      (∑ x ∈ SA, f x) + (∑ x ∈ SB, f x) + (∑ x ∈ SC, f x) := by
    simp only [row]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC]
  have hAB : Disjoint SA SB := by
    dsimp [SA, SB]
    exact edge_child_disjoint G r ht hr
  have hAC : Disjoint SA SC := by
    dsimp [SA, SC]
    exact edge_distant_disjoint G r ht hr
  have hBC : Disjoint SB SC := by
    dsimp [SB, SC]
    exact child_distant_disjoint G r ht hr
  have hABC : Disjoint (SA ∪ SB) SC := by
    rw [Finset.disjoint_union_left]
    exact ⟨hAC, hBC⟩
  have hUnion : (∑ x ∈ S, f x) =
      (∑ x ∈ SA, f x) + (∑ x ∈ SB, f x) + (∑ x ∈ SC, f x) := by
    dsimp [S]
    rw [Finset.sum_union hABC, Finset.sum_union hAB]
  have hLHS' : (∑ v ∈ univ.erase r, row G r v p) = ∑ x ∈ S, f x := by
    rw [hLHS, ← hUnion]
  have hInjOn : Set.InjOn g ↑S := by
    intro x hx y hy hxy
    have hxlt : G.dist r x.1 < G.dist r x.2 := by
      apply dist_lt_of_mem_rowPairs G r ht hr
      dsimp [S, SA, SB, SC] at hx ⊢
      exact hx
    have hylt : G.dist r y.1 < G.dist r y.2 := by
      apply dist_lt_of_mem_rowPairs G r ht hr
      dsimp [S, SA, SB, SC] at hy ⊢
      exact hy
    dsimp [g] at hxy
    obtain ⟨h1, h2⟩ := canon_inj_of_dist_lt G r hxlt hylt hxy
    exact Prod.ext h1 h2
  have hterm : ∀ x ∈ S, f x = f (g x) := by
    intro x hx
    dsimp [f, g]
    exact ratio_pair_canon G x.1 x.2 p
  have hImgSum : (∑ x ∈ S, f x) = ∑ y ∈ S.image g, f y := by
    calc
      (∑ x ∈ S, f x) = ∑ x ∈ S, f (g x) :=
        Finset.sum_congr rfl (fun x hx => hterm x hx)
      _ = ∑ y ∈ S.image g, f y :=
        (Finset.sum_image (f := f) (g := g) hInjOn).symm
  have hSub : S.image g ⊆ T := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hlt : G.dist r x.1 < G.dist r x.2 := by
      apply dist_lt_of_mem_rowPairs G r ht hr
      dsimp [S, SA, SB, SC] at hx ⊢
      exact hx
    have hne : x.1 ≠ x.2 := by
      intro he
      rw [he] at hlt
      exact lt_irrefl _ hlt
    rw [Finset.mem_filter]
    constructor
    · exact mem_univ _
    · dsimp [g]
      exact min_lt_max.mpr hne
  have hnonneg : ∀ y ∈ T, y ∉ S.image g → 0 ≤ f y := by
    intro y hy _
    have hyf : y.1 < y.2 := (Finset.mem_filter.mp hy).2
    have hn2 : 2 ≤ n := by
      have h1 : y.1.val < y.2.val := hyf
      have h2 : y.2.val < n := y.2.isLt
      omega
    have hden : 0 ≤ (n : ℝ) - 2 := by
      have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hrat : 0 ≤ ratio G y.1 y.2 := by
      unfold ratio
      exact div_nonneg (abs_nonneg _) hden
    dsimp [f]
    rcases hrat.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow hp.ne']
    · exact (Real.rpow_pos_of_pos hpos p).le
  have hLeSub := Finset.sum_le_sum_of_subset_of_nonneg hSub hnonneg
  have hScore : (∑ y ∈ T, f y) = score G p := by
    dsimp [T, f]
    exact sum_target_eq_score G p
  rw [hLHS', hImgSum]
  exact hLeSub.trans_eq hScore

end StarThreshold
