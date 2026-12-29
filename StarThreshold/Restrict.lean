import StarThreshold.Root
import StarThreshold.Midpoint

/-! Induce the finite branch data on a component at depth one. -/
open Finset SimpleGraph
noncomputable section
namespace StarThreshold.Rooted
variable {n : ℕ} {G : SimpleGraph (Fin n)} {r x : Fin n}

private lemma next_vertex {v : Fin n} (H : Rooted G r) (hv : 1 < (below G r v).card) :
    (children G r v).Nonempty := by
  obtain ⟨u, hu, w, hw, hne⟩ := one_lt_card.mp hv
  have : ∃ z ∈ below G r v, z ≠ v := by
    by_cases e : u = v
    · exact ⟨w, hw, fun h => hne (e.trans h.symm)⟩
    exact ⟨u, hu, e⟩
  obtain ⟨z,hz,hzv⟩ := this
  obtain ⟨hy,hd⟩ := H.level z (G.dist r v+1) (H.strict hz hzv)
  exact ⟨_, mem_filter.mpr ⟨H.ordered hz hy (by omega), hd⟩⟩

private lemma sub_count (H : Rooted G r) (v : ↥(below G r x)) :
    ((below G r v.val).subtype (· ∈ below G r x)).card = (below G r v.val).card := by
  rw [card_subtype, filter_true_of_mem (fun _ hz => H.nest v.property hz)]

/-- Restriction preserves the subtree and child sets, with their labels restricted to the branch. -/
def restrict (H : Rooted G r) (hx : G.dist r x = 1) (hb : 2 ≤ (below G r x).card) :
    Branch ↥(below G r x) where
  sub v := (below G r v.val).subtype (· ∈ below G r x)
  depth v := G.dist r v.val
  kids v := (children G r v.val).subtype (· ∈ below G r x)
  atLeastTwo := by rwa [Fintype.card_coe]
  depth_pos v := hx ▸ below_depth v.property
  self v := mem_subtype.mpr (below_self _ _ _)
  nested h := subtype_mono (H.nest (mem_subtype.mp h))
  deeper h he := H.strict (mem_subtype.mp h) (fun e => he (Subtype.ext e))
  comparable h₁ h₂ := by
    rw [mem_subtype, mem_subtype]
    exact (H.compare (mem_subtype.mp h₁) (mem_subtype.mp h₂)).symm
  above v i hi hle := by
    obtain ⟨hu,hd⟩ := H.level v.val i hle
    exact ⟨⟨_, H.ordered v.property hu (by omega)⟩, mem_subtype.mpr hu, hd⟩
  child h := mem_subtype.mpr (mem_filter.mp (mem_subtype.mp h)).1
  child_ne h e := by
    subst_vars
    have he := (mem_filter.mp (mem_subtype.mp h)).2
    omega
  hasChild v hv := by
    rw [H.sub_count v] at hv
    obtain ⟨u,hu⟩ := H.next_vertex hv
    exact ⟨⟨u, H.nest v.property (mem_filter.mp hu).1⟩, mem_subtype.mpr hu⟩
  leafParent w hw := by
    rw [H.sub_count w] at hw
    have hne : w.val ≠ x := by intro e; rw [e] at hw; omega
    have hlt := H.strict w.property hne
    have hn : w.val ≠ r := by intro e; rw [e, dist_self] at hlt; omega
    obtain ⟨hp,hd,_⟩ := H.par hn
    exact ⟨⟨parent G r w.val, H.ordered w.property hp (by omega)⟩,
      mem_subtype.mpr (mem_filter.mpr ⟨hp,hd.symm⟩)⟩

variable (H : Rooted G r) (hx : G.dist r x = 1) (hb : 2 ≤ (below G r x).card)

lemma restricted_size (v : ↥(below G r x)) : (H.restrict hx hb).size v =
    ((below G r v.val).card:ℝ) := congrArg Nat.cast (H.sub_count v)

lemma far_eq (v : ↥(below G r x)) : (H.restrict hx hb).far v =
    (distant G r v.val).subtype (· ∈ below G r x) := by
  ext z
  simp only [Branch.far, restrict, mem_filter, mem_subtype, distant]

/-- Choose the middle level indexed by `t = 1,2`. Values off the relevant pairs
are arbitrary and will never enter a sum. -/
private def mid (_H : Rooted G r) (t : ℕ) (v z : ↥(below G r x)) : ↥(below G r x) :=
  let y := atDepth G r z.val ((G.dist r v.val + G.dist r z.val + t) / 2)
  if h : y ∈ below G r x then ⟨y,h⟩ else v

private lemma mid_spec (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 2) {v z : ↥(below G r x)}
    (hz : z ∈ (H.restrict hx hb).far v) :
    z.val ∈ below G r (H.mid t v z).val ∧ (H.mid t v z).val ∈ below G r v.val ∧
      G.dist r (H.mid t v z).val = (G.dist r v.val + G.dist r z.val + t)/2 := by
  rw [H.far_eq hx hb, mem_subtype, distant, mem_filter] at hz
  obtain ⟨h₁,h₂⟩ := H.level z.val ((G.dist r v.val + G.dist r z.val + t)/2) (by omega)
  have hv := H.ordered hz.1 h₁ (by omega)
  have hy := H.nest v.property hv
  dsimp only [mid]
  rw [dif_pos hy]
  exact ⟨h₁,hv,h₂⟩

def midpoints : (H.restrict hx hb).Midpoints where
  left := H.mid 1
  right := H.mid 2
  first _ _ hz := mem_subtype.mpr (H.mid_spec hx hb 1 le_rfl (by decide) hz).2.1
  second _ _ hz := mem_subtype.mpr (H.mid_spec hx hb 2 (by decide) le_rfl hz).2.1
  depth_sum v z hz := by
    have h₁ := (H.mid_spec hx hb 1 le_rfl (by decide) hz).2.2
    have h₂ := (H.mid_spec hx hb 2 (by decide) le_rfl hz).2.2
    change G.dist r (H.mid 1 v z).val + G.dist r (H.mid 2 v z).val =
      G.dist r v.val + G.dist r z.val + 1
    omega

include H

lemma edge_ratio {v : Fin n} (hv : v ≠ r) :
    ratio G (parent G r v) v = ((n:ℝ) - 2 * (below G r v).card) / ((n:ℝ)-2) := by
  obtain ⟨ha,hd,_⟩ := H.par hv
  rw [H.middle_ratio ha (below_self G r v) (below_self G r v) (by omega) (by omega) (by omega)]
  ring

lemma grand_ratio {v z : Fin n} (hv : v ≠ r) (hz : z ∈ children G r v) :
    ratio G (parent G r v) z = ((n:ℝ) - (below G r v).card - (below G r z).card) / ((n:ℝ)-2) := by
  obtain ⟨ha,hd,_⟩ := H.par hv
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  exact H.middle_ratio (H.nest ha h) h (below_self _ _ _) (by omega) (by omega) (by omega)


lemma branch_sum (p : ℝ) :
    (H.restrict hx hb).shortCost n p + (H.restrict hx hb).midCost (H.midpoints hx hb) n p =
      ∑ v ∈ below G r x, row G r v p := by
  rw [Branch.shortCost, Branch.midCost, ← sum_add_distrib,
    sum_subtype (below G r x) (p := fun v => v ∈ below G r x) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro v _
  have hv := below_depth v.property
  have hne : v.val ≠ r := by intro e; rw [e, dist_self] at hv; omega
  unfold row
  simp only [H.restricted_size hx hb, H.edge_ratio hne]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) rfl
    have hm : ∀ z ∈ children G r v.val, z ∈ below G r x :=
      fun _ h => H.nest v.property (mem_filter.mp h).1
    rw [← sum_subtype_of_mem _ hm]
    apply sum_congr rfl
    intro z hz
    rw [H.grand_ratio hne (mem_subtype.mp hz)]
  · rw [H.far_eq hx hb]
    have hm : ∀ z ∈ distant G r v.val, z ∈ below G r x :=
      fun _ h => H.nest v.property (mem_filter.mp h).1
    rw [← sum_subtype_of_mem _ hm]
    apply sum_congr rfl
    intro z hz
    have hz' : z ∈ (H.restrict hx hb).far v := by rwa [H.far_eq hx hb]
    obtain ⟨h1,_,e1⟩ := H.mid_spec hx hb 1 le_rfl (by decide) hz'
    obtain ⟨h2,_,e2⟩ := H.mid_spec hx hb 2 (by decide) le_rfl hz'
    obtain ⟨hh,hd⟩ := mem_filter.mp (mem_subtype.mp hz)
    rw [H.middle_ratio hh h1 h2 (by omega) e1 e2]
    rfl

end StarThreshold.Rooted
