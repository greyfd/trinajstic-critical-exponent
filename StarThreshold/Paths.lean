import StarThreshold.Geometry

/-! Tree paths, depth layers and centroids. -/

open Finset SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} {G : SimpleGraph (Fin n)}

private lemma mem_below {r v z : Fin n} :
    z ∈ below G r v ↔ G.dist r v + G.dist v z = G.dist r z := by
  simp [below]

theorem tree_split (ht : G.IsTree) {r v z : Fin n}
    (h : z ∈ below G r v) (w : Fin n) :
    w ∈ below G r v ∨ w ∈ below G z v := by
  classical
  have hd : G.dist r v + G.dist v z = G.dist r z := (mem_below).1 h
  obtain ⟨p1, hp1path, hp1len⟩ := ht.connected.exists_path_of_dist r v
  obtain ⟨p2, hp2path, hp2len⟩ := ht.connected.exists_path_of_dist v z
  let p : G.Walk r z := p1.append p2
  have hp_len : p.length = G.dist r z := by
    simp [p, hp1len, hp2len, hd]
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
  have hv_p : v ∈ p.support := by
    rw [show p = p1.append p2 from rfl, Walk.mem_support_append_iff]
    exact Or.inl p1.end_mem_support
  obtain ⟨a, hapath, halen⟩ := ht.connected.exists_path_of_dist r w
  obtain ⟨b, hbpath, hblen⟩ := ht.connected.exists_path_of_dist w z
  let uw : G.Walk r z := a.append b
  let c : G.Path r z := uw.toPath
  have hcval : (c : G.Walk r z) = p := by
    have heq := ht.isAcyclic.path_unique c ⟨p, hp_path⟩
    exact congrArg Subtype.val heq
  have hv_c : v ∈ (c : G.Walk r z).support := by
    rw [hcval]
    exact hv_p
  have hv_ab : v ∈ uw.support := Walk.support_toPath_subset_support uw hv_c
  change v ∈ (a.append b).support at hv_ab
  rw [Walk.mem_support_append_iff] at hv_ab
  rcases hv_ab with hva | hvb
  · left
    rw [mem_below]
    obtain ⟨q, s, hq, hs, hqs⟩ := hapath.mem_support_iff_exists_append.mp hva
    have hqlen : q.length = G.dist r v :=
      length_eq_dist_of_subwalk halen (Walk.isSubwalk_of_append_left hqs)
    have hslen : s.length = G.dist v w :=
      length_eq_dist_of_subwalk halen (Walk.isSubwalk_of_append_right hqs)
    have hlen := congrArg Walk.length hqs
    simp only [Walk.length_append] at hlen
    rw [hqlen, hslen, halen] at hlen
    exact hlen.symm
  · right
    rw [mem_below]
    obtain ⟨q, s, hq, hs, hqs⟩ := hbpath.mem_support_iff_exists_append.mp hvb
    have hqlen : q.length = G.dist w v :=
      length_eq_dist_of_subwalk hblen (Walk.isSubwalk_of_append_left hqs)
    have hslen : s.length = G.dist v z :=
      length_eq_dist_of_subwalk hblen (Walk.isSubwalk_of_append_right hqs)
    have hlen := congrArg Walk.length hqs
    simp only [Walk.length_append] at hlen
    rw [hqlen, hslen, hblen] at hlen
    calc G.dist z v + G.dist v w
        = G.dist v z + G.dist w v := by
          rw [show G.dist z v = G.dist v z from SimpleGraph.dist_comm,
            show G.dist v w = G.dist w v from SimpleGraph.dist_comm]
      _ = G.dist w v + G.dist v z := Nat.add_comm _ _
      _ = G.dist w z := hlen.symm
      _ = G.dist z w := SimpleGraph.dist_comm

theorem atDepth_spec (ht : G.IsTree) (r z : Fin n) (i : ℕ) (hi : i ≤ G.dist r z) :
    z ∈ below G r (atDepth G r z i) ∧ G.dist r (atDepth G r z i) = i := by
  classical
  obtain ⟨p, hppath, hplen⟩ := ht.connected.exists_path_of_dist r z
  let v : Fin n := p.getVert i
  have htake_len : (p.take i).length = i := by
    simp [Walk.take_length, hplen, hi]
  have hsub_take : (p.take i).length = G.dist r v :=
    length_eq_dist_of_subwalk hplen (Walk.isSubwalk_take p i)
  have hdist_rv : G.dist r v = i := by
    rw [← hsub_take, htake_len]
  have hdrop_len : (p.drop i).length = G.dist r z - i := by
    rw [Walk.drop_length, hplen]
  have hsub_drop : (p.drop i).length = G.dist v z :=
    length_eq_dist_of_subwalk hplen (Walk.isSubwalk_drop p i)
  have hdist_vz : G.dist v z = G.dist r z - i := by
    rw [← hsub_drop, hdrop_len]
  have hmem : z ∈ below G r v := by
    rw [mem_below]
    rw [hdist_rv, hdist_vz]
    omega
  have hex : ∃ u, z ∈ below G r u ∧ G.dist r u = i := ⟨v, hmem, hdist_rv⟩
  have hspec := hex.choose_spec
  have hat : atDepth G r z i = hex.choose := by
    rw [atDepth, dif_pos hex]
  rw [hat]
  exact hspec

private lemma adj_below_dist (ht : G.IsTree) {r u w : Fin n} (hru : G.Adj r u) :
    (w ∈ below G r u ∧ G.dist r w = G.dist u w + 1) ∨
    (w ∉ below G r u ∧ G.dist u w = G.dist r w + 1) := by
  have hdu : G.dist r u = 1 := G.dist_eq_one_iff_adj.mpr hru
  by_cases hw : w ∈ below G r u
  · left
    refine ⟨hw, ?_⟩
    have hd := (mem_below).1 hw
    rw [hdu] at hd
    omega
  · right
    refine ⟨hw, ?_⟩
    have hdich := ht.dist_eq_dist_add_one_of_adj w hru
    rcases hdich with h1 | h2
    · rw [show G.dist w r = G.dist r w from SimpleGraph.dist_comm,
        show G.dist w u = G.dist u w from SimpleGraph.dist_comm] at h1
      exfalso
      apply hw
      rw [mem_below]
      rw [hdu]
      omega
    · rw [show G.dist w r = G.dist r w from SimpleGraph.dist_comm,
        show G.dist w u = G.dist u w from SimpleGraph.dist_comm] at h2
      omega

private lemma child_sum_identity (ht : G.IsTree) {r u : Fin n} (hru : G.Adj r u) :
    (∑ w : Fin n, (G.dist u w : ℤ)) + 2 * ((below G r u).card : ℤ) =
    (∑ w : Fin n, (G.dist r w : ℤ)) + (n : ℤ) := by
  classical
  let B := below G r u
  have hdiff : (∑ w : Fin n, (G.dist u w : ℤ)) - (∑ w : Fin n, (G.dist r w : ℤ)) =
      (n : ℤ) - 2 * (B.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ w : Fin n, ((G.dist u w : ℤ) - (G.dist r w : ℤ)))
          = ∑ w : Fin n, (if w ∈ B then (-1 : ℤ) else 1) := by
            apply Finset.sum_congr rfl
            intro w _
            rcases adj_below_dist ht hru (w := w) with ⟨hwb, hd⟩ | ⟨hwb, hd⟩
            · rw [if_pos hwb, hd]
              omega
            · rw [if_neg hwb, hd]
              omega
      _ = (n : ℤ) - 2 * (B.card : ℤ) := by
            let C := (Finset.univ : Finset (Fin n)).filter fun w => w ∉ B
            have hsplit := Finset.sum_filter_add_sum_filter_not
              (s := (Finset.univ : Finset (Fin n))) (p := fun w => w ∈ B)
              (f := fun w : Fin n => if w ∈ B then (-1 : ℤ) else 1)
            have hBfilter : (Finset.univ : Finset (Fin n)).filter (fun w => w ∈ B) = B := by
              ext w; simp
            have hCfilter : (Finset.univ : Finset (Fin n)).filter (fun w => ¬ w ∈ B) = C := rfl
            rw [hBfilter, hCfilter] at hsplit
            have hsumB : (∑ w ∈ B, (if w ∈ B then (-1 : ℤ) else 1)) = -(B.card : ℤ) := by
              calc (∑ w ∈ B, (if w ∈ B then (-1 : ℤ) else 1))
                  = ∑ w ∈ B, (-1 : ℤ) :=
                    Finset.sum_congr rfl (fun w hw => by rw [if_pos hw])
                _ = -(B.card : ℤ) := by simp [Finset.sum_const]
            have hsumC : (∑ w ∈ C, (if w ∈ B then (-1 : ℤ) else 1)) = (C.card : ℤ) := by
              calc (∑ w ∈ C, (if w ∈ B then (-1 : ℤ) else 1))
                  = ∑ w ∈ C, (1 : ℤ) :=
                    Finset.sum_congr rfl (fun w hw => by
                      rw [if_neg (Finset.mem_filter.mp hw).2])
                _ = (C.card : ℤ) := by simp [Finset.sum_const]
            have hcard : B.card + C.card = n := by
              have := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (Fin n))) (p := fun w => w ∈ B)
              rw [hBfilter, hCfilter] at this
              simpa using this
            have hsub : (n : ℤ) - (B.card : ℤ) = (C.card : ℤ) := by
              have : (B.card : ℤ) + (C.card : ℤ) = (n : ℤ) := by exact_mod_cast hcard
              omega
            rw [← hsplit, hsumB, hsumC]
            omega
  change (∑ w : Fin n, (G.dist u w : ℤ)) - (∑ w : Fin n, (G.dist r w : ℤ)) =
      (n : ℤ) - 2 * ((below G r u).card : ℤ) at hdiff
  omega

private lemma below_trans (ht : G.IsTree) {r v z w : Fin n}
    (hz : z ∈ below G r v) (hw : w ∈ below G r z) :
    w ∈ below G r v := by
  have hzv : G.dist r v + G.dist v z = G.dist r z := (mem_below).1 hz
  have hzw : G.dist r z + G.dist z w = G.dist r w := (mem_below).1 hw
  rcases tree_split ht hz w with h | h
  · exact h
  · have hh : G.dist z v + G.dist v w = G.dist z w := (mem_below).1 h
    have hcomm : G.dist z v = G.dist v z := SimpleGraph.dist_comm
    have htri : G.dist r w ≤ G.dist r v + G.dist v w :=
      ht.connected.dist_triangle (u := r) (v := v) (w := w)
    have heq : G.dist r w = G.dist r v + G.dist v w + 2 * G.dist v z := by
      omega
    have hzero : G.dist v z = 0 := by omega
    have hvz : v = z := (ht.connected.dist_eq_zero_iff).mp hzero
    subst v
    rw [mem_below]
    exact hzw

theorem tree_centroid (ht : G.IsTree) :
    ∃ r, ∀ v : Fin n, v ≠ r → 2 * (below G r v).card ≤ n := by
  classical
  haveI : Nonempty (Fin n) := ht.connected.nonempty
  let F : Fin n → ℤ := fun r => ∑ w : Fin n, (G.dist r w : ℤ)
  obtain ⟨r, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) F Finset.univ_nonempty
  refine ⟨r, ?_⟩
  intro v hne
  have hvpos : 0 < G.dist r v := ht.connected.pos_dist_of_ne hne.symm
  have hi : 1 ≤ G.dist r v := hvpos
  obtain ⟨hv_below_u, hdu⟩ := atDepth_spec ht r v 1 hi
  let u := atDepth G r v 1
  have hru : G.Adj r u := G.dist_eq_one_iff_adj.mp hdu
  have hchild : 2 * (below G r u).card ≤ n := by
    have hmin_u : F r ≤ F u := hmin u (Finset.mem_univ u)
    have hid := child_sum_identity ht hru
    have hint : (2 * (below G r u).card : ℤ) ≤ (n : ℤ) := by
      have hmin' : (∑ w : Fin n, (G.dist r w : ℤ)) ≤
          (∑ w : Fin n, (G.dist u w : ℤ)) := hmin_u
      have hid' : (∑ w : Fin n, (G.dist u w : ℤ)) +
          2 * ((below G r u).card : ℤ) =
          (∑ w : Fin n, (G.dist r w : ℤ)) + (n : ℤ) := hid
      omega
    exact_mod_cast hint
  have hsub : below G r v ⊆ below G r u := fun w hw => below_trans ht hv_below_u hw
  have hcard : (below G r v).card ≤ (below G r u).card := Finset.card_le_card hsub
  exact (Nat.mul_le_mul_left 2 hcard).trans hchild

end StarThreshold
