import StarThreshold.Geometry

open Finset SimpleGraph
noncomputable section
namespace StarThreshold

/-! An explicit balanced double broom on `Fin (k + 2 * a)`. -/

/-- Two vertices are adjacent when their positions differ by one. -/
def broom (n k a : ℕ) : SimpleGraph (Fin n) where
  Adj u v := position k a u.val + 1 = position k a v.val ∨
    position k a v.val + 1 = position k a u.val
  symm := ⟨by
    intro u v h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩
  loopless := ⟨by
    intro u h
    rcases h with h | h <;> omega⟩

lemma position_of_lt {k a i : ℕ} (h : i < k) : position k a i = i + 1 := by
  simp [position, h]

lemma position_of_mid {k a i : ℕ} (h1 : k ≤ i) (h2 : i < k + a) :
    position k a i = 0 := by
  unfold position
  rw [if_neg (by omega), if_pos h2]

lemma position_of_right {k a i : ℕ} (h : k + a ≤ i) :
    position k a i = k + 1 := by
  unfold position
  rw [if_neg (by omega), if_neg (by omega)]

lemma position_eq_zero_iff {k a i : ℕ} :
    position k a i = 0 ↔ k ≤ i ∧ i < k + a := by
  constructor
  · intro h
    by_contra hc
    by_cases hik : i < k
    · rw [position_of_lt hik] at h; omega
    · have hki : k ≤ i := by omega
      by_cases hia : i < k + a
      · exact hc ⟨hki, hia⟩
      · rw [position_of_right (by omega)] at h; omega
  · rintro ⟨hki, hia⟩
    exact position_of_mid hki hia

lemma position_eq_top_iff {k a i : ℕ} :
    position k a i = k + 1 ↔ k + a ≤ i := by
  constructor
  · intro h
    by_contra hc
    have hia : i < k + a := by omega
    by_cases hik : i < k
    · rw [position_of_lt hik] at h; omega
    · rw [position_of_mid (by omega) hia] at h; omega
  · intro h
    exact position_of_right h

lemma position_le_top (k a i : ℕ) : position k a i ≤ k + 1 := by
  by_cases hik : i < k
  · rw [position_of_lt hik]; omega
  · by_cases hia : i < k + a
    · rw [position_of_mid (by omega) hia]; omega
    · rw [position_of_right (by omega)]

lemma broom_adj_iff {n k a : ℕ} (u v : Fin n) :
    (broom n k a).Adj u v ↔
      position k a u.val + 1 = position k a v.val ∨
        position k a v.val + 1 = position k a u.val := Iff.rfl

/-- Every positive position has a neighbor one step lower. -/
lemma exists_adj_position_pred {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (u : Fin n) (hp : 0 < position k a u.val) :
    ∃ v : Fin n, (broom n k a).Adj u v ∧
      position k a v.val = position k a u.val - 1 := by
  have hle : position k a u.val ≤ k + 1 := position_le_top k a u.val
  by_cases h1 : position k a u.val = 1
  · let v : Fin n := ⟨k, by omega⟩
    have hvpos : position k a v.val = 0 := by
      dsimp [v]
      exact position_of_mid (le_refl k) (by omega)
    refine ⟨v, ?_, ?_⟩
    · right
      rw [hvpos, h1]
    · rw [hvpos, h1]
  · by_cases h2 : position k a u.val ≤ k
    · let v : Fin n := ⟨position k a u.val - 2, by omega⟩
      have hvlt : v.val < k := by dsimp [v]; omega
      have hvpos : position k a v.val = position k a u.val - 1 := by
        rw [position_of_lt hvlt]
        dsimp [v]
        omega
      refine ⟨v, ?_, ?_⟩
      · right
        rw [hvpos]
        omega
      · exact hvpos
    · let v : Fin n := ⟨k - 1, by omega⟩
      have hvlt : v.val < k := by dsimp [v]; omega
      have hvpos : position k a v.val = k := by
        rw [position_of_lt hvlt]
        dsimp [v]
        omega
      have htop : position k a u.val = k + 1 := by omega
      refine ⟨v, ?_, ?_⟩
      · right
        rw [hvpos, htop]
      · rw [hvpos, htop]
        omega

/-- A monotone walk between vertices with increasing positions. -/
lemma exists_walk_up {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) {u v : Fin n}
    (h : position k a u.val < position k a v.val) :
    ∃ W : (broom n k a).Walk u v,
      W.length = position k a v.val - position k a u.val := by
  let p := position k a u.val
  have htarget : position k a v.val = p + (position k a v.val - p) := by
    omega
  have hpos : ∃ d, position k a v.val = p + (d + 1) :=
    ⟨position k a v.val - p - 1, by omega⟩
  rcases hpos with ⟨d, hd⟩
  have aux : ∀ d (v : Fin n), position k a v.val = p + (d + 1) →
      ∃ W : (broom n k a).Walk u v, W.length = d + 1 := by
    intro d
    induction d with
    | zero =>
        intro v hv
        have hadj : (broom n k a).Adj u v := by
          apply Or.inl
          rw [hv]
        exact ⟨Walk.cons hadj Walk.nil, by simp⟩
    | succ d ih =>
        intro v hv
        have hpv : 0 < position k a v.val := by omega
        obtain ⟨w, hvw, hwpos⟩ :=
          exists_adj_position_pred hk ha he v hpv
        have hw : position k a w.val = p + (d + 1) := by
          rw [hwpos, hv]
          omega
        obtain ⟨W, hW⟩ := ih w hw
        refine ⟨W.append (Walk.cons hvw.symm Walk.nil), ?_⟩
        rw [Walk.length_append, hW]
        simp
  obtain ⟨W, hW⟩ := aux d v hd
  exact ⟨W, by omega⟩

/-- Distinct vertices with equal positions are leaves sharing a neighbor. -/
lemma exists_walk_pos_eq_of_ne {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) {u v : Fin n} (hne : u ≠ v)
    (hpos : position k a u.val = position k a v.val) :
    ∃ W : (broom n k a).Walk u v, W.length = 2 := by
  have hp0 : position k a u.val = 0 ∨ position k a u.val = k + 1 := by
    by_cases h0 : position k a u.val = 0
    · exact Or.inl h0
    · right
      by_cases htop : position k a u.val = k + 1
      · exact htop
      · exfalso
        have hu_lt : u.val < k := by
          by_contra hge
          have hkge : k ≤ u.val := by omega
          by_cases hmid : u.val < k + a
          · exact h0 (position_of_mid hkge hmid)
          · exact htop (position_of_right (by omega))
        have hv_lt : v.val < k := by
          by_contra hge
          have hkge : k ≤ v.val := by omega
          by_cases hmid : v.val < k + a
          · exact h0 (hpos.trans (position_of_mid hkge hmid))
          · exact htop (hpos.trans (position_of_right (by omega)))
        apply hne
        apply Fin.ext
        rw [position_of_lt hu_lt, position_of_lt hv_lt] at hpos
        omega
  rcases hp0 with hp0 | hp0
  · have hpv0 : position k a v.val = 0 := hpos ▸ hp0
    let w : Fin n := ⟨0, by omega⟩
    have hwpos : position k a w.val = 1 := by
      dsimp [w]
      rw [position_of_lt (by omega)]
    have huw : (broom n k a).Adj u w := by
      left
      rw [hp0, hwpos]
    have hwv : (broom n k a).Adj w v := by
      right
      rw [hpv0, hwpos]
    exact ⟨Walk.cons huw (Walk.cons hwv Walk.nil), by simp⟩
  · have hpvtop : position k a v.val = k + 1 := hpos ▸ hp0
    let w : Fin n := ⟨k - 1, by omega⟩
    have hwpos : position k a w.val = k := by
      dsimp [w]
      rw [position_of_lt (by omega)]
      omega
    have huw : (broom n k a).Adj u w := by
      right
      rw [hp0, hwpos]
    have hwv : (broom n k a).Adj w v := by
      left
      rw [hwpos, hpvtop]
    exact ⟨Walk.cons huw (Walk.cons hwv Walk.nil), by simp⟩

/-- Absolute difference of positions. -/
def posDist (p q : ℕ) : ℕ := (p - q) + (q - p)

lemma posDist_eq_one_of_adj {n k a : ℕ} {u v : Fin n}
    (h : (broom n k a).Adj u v) :
    posDist (position k a u.val) (position k a v.val) = 1 := by
  rcases h with h | h <;> unfold posDist <;> omega

lemma posDist_triangle (p q r : ℕ) :
    posDist p r ≤ posDist p q + posDist q r := by
  unfold posDist
  omega

lemma walk_posDist_le {n k a : ℕ} {u v : Fin n}
    (W : (broom n k a).Walk u v) :
    posDist (position k a u.val) (position k a v.val) ≤ W.length := by
  induction W with
  | nil => simp [posDist]
  | cons hadj W ih =>
      rename_i u' v' w'
      have h1 := posDist_eq_one_of_adj hadj
      have h2 := posDist_triangle (position k a u'.val)
        (position k a v'.val) (position k a w'.val)
      calc
        posDist (position k a u'.val) (position k a w'.val) ≤
            posDist (position k a u'.val) (position k a v'.val) +
              posDist (position k a v'.val) (position k a w'.val) := h2
        _ = 1 + posDist (position k a v'.val) (position k a w'.val) := by rw [h1]
        _ ≤ 1 + W.length := by omega
        _ = (Walk.cons hadj W).length := by
          rw [Walk.length_cons]
          omega

lemma walk_length_ge_two_of_pos_eq {n k a : ℕ} {u v : Fin n}
    (hne : u ≠ v) (hpos : position k a u.val = position k a v.val)
    (W : (broom n k a).Walk u v) : 2 ≤ W.length := by
  cases W with
  | nil => exact (hne rfl).elim
  | cons hadj W' =>
      cases W' with
      | nil =>
          have h1 := posDist_eq_one_of_adj hadj
          have h0 : posDist (position k a u.val) (position k a v.val) = 0 := by
            unfold posDist
            omega
          omega
      | cons hadj' W'' =>
          simp

lemma broom_metric {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) :
    BroomMetric (broom n k a) k a := by
  intro u v
  by_cases huv : u = v
  · subst v
    simp
  · by_cases hpos : position k a u.val = position k a v.val
    · obtain ⟨W2, hW2⟩ := exists_walk_pos_eq_of_ne hk ha he huv hpos
      have hreach : (broom n k a).Reachable u v := ⟨W2⟩
      obtain ⟨Wd, hWd⟩ := hreach.exists_walk_length_eq_dist
      have hlow : 2 ≤ (broom n k a).dist u v := by
        rw [← hWd]
        exact walk_length_ge_two_of_pos_eq huv hpos Wd
      have hup : (broom n k a).dist u v ≤ 2 := by
        have h := SimpleGraph.dist_le W2
        rw [hW2] at h
        exact h
      have heq : (broom n k a).dist u v = 2 := le_antisymm hup hlow
      rw [heq]
      simp [huv, hpos]
    · rcases lt_or_gt_of_ne hpos with hlt | hgt
      · obtain ⟨W, hW⟩ := exists_walk_up hk ha he hlt
        have hWlen : W.length =
            posDist (position k a u.val) (position k a v.val) := by
          rw [hW]
          unfold posDist
          omega
        have hup : (broom n k a).dist u v ≤
            posDist (position k a u.val) (position k a v.val) := by
          have h := SimpleGraph.dist_le W
          rw [hWlen] at h
          exact h
        have hreach : (broom n k a).Reachable u v := ⟨W⟩
        obtain ⟨Wd, hWd⟩ := hreach.exists_walk_length_eq_dist
        have hlow : posDist (position k a u.val) (position k a v.val) ≤
            (broom n k a).dist u v := by
          rw [← hWd]
          exact walk_posDist_le Wd
        have heq := le_antisymm hup hlow
        rw [heq]
        simp [huv, hpos, posDist]
      · obtain ⟨W, hW⟩ := exists_walk_up hk ha he (u := v) (v := u) hgt
        have hWlen : W.reverse.length =
            posDist (position k a u.val) (position k a v.val) := by
          rw [Walk.length_reverse, hW]
          unfold posDist
          omega
        have hup : (broom n k a).dist u v ≤
            posDist (position k a u.val) (position k a v.val) := by
          have h := SimpleGraph.dist_le W.reverse
          rw [hWlen] at h
          exact h
        have hreach : (broom n k a).Reachable u v := ⟨W.reverse⟩
        obtain ⟨Wd, hWd⟩ := hreach.exists_walk_length_eq_dist
        have hlow : posDist (position k a u.val) (position k a v.val) ≤
            (broom n k a).dist u v := by
          rw [← hWd]
          exact walk_posDist_le Wd
        have heq := le_antisymm hup hlow
        rw [heq]
        simp [huv, hpos, posDist]

def broomParentIdx (k a i : ℕ) : ℕ :=
  if i < k then i - 1 else if i < k + a then 0 else k - 1

def broomParent {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) : Fin n :=
  ⟨broomParentIdx k a v.val, by
    have hv : v.val < n := v.isLt
    unfold broomParentIdx
    split_ifs with h1 h2 <;> omega⟩

lemma broomParent_val_of_lt {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) (h : v.val < k) :
    (broomParent hk ha he v).val = v.val - 1 := by
  simp [broomParent, broomParentIdx, h]

lemma broomParent_val_of_mid {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) (h1 : k ≤ v.val) (h2 : v.val < k + a) :
    (broomParent hk ha he v).val = 0 := by
  have hnot : ¬ v.val < k := by omega
  simp [broomParent, broomParentIdx, hnot, h2]

lemma broomParent_val_of_right {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) (h : k + a ≤ v.val) :
    (broomParent hk ha he v).val = k - 1 := by
  have hnot1 : ¬ v.val < k := by omega
  have hnot2 : ¬ v.val < k + a := by omega
  simp [broomParent, broomParentIdx, hnot1, hnot2]

lemma broomParent_val_lt {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) (hv : v.val ≠ 0) :
    (broomParent hk ha he v).val < v.val := by
  by_cases h1 : v.val < k
  · rw [broomParent_val_of_lt hk ha he v h1]
    omega
  · by_cases h2 : v.val < k + a
    · rw [broomParent_val_of_mid hk ha he v (by omega) h2]
      omega
    · rw [broomParent_val_of_right hk ha he v (by omega)]
      omega

lemma broom_adj_parent {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) (v : Fin n) (hv : v.val ≠ 0) :
    (broom n k a).Adj v (broomParent hk ha he v) := by
  by_cases h1 : v.val < k
  · have hpv : position k a v.val = v.val + 1 := position_of_lt h1
    have hpval := broomParent_val_of_lt hk ha he v h1
    have hplt : (broomParent hk ha he v).val < k := by omega
    have hpp : position k a (broomParent hk ha he v).val =
        (broomParent hk ha he v).val + 1 := position_of_lt hplt
    right
    rw [hpv, hpp, hpval]
    omega
  · by_cases h2 : v.val < k + a
    · have hpv : position k a v.val = 0 := position_of_mid (by omega) h2
      have hpval := broomParent_val_of_mid hk ha he v (by omega) h2
      have hplt : (broomParent hk ha he v).val < k := by omega
      have hpp : position k a (broomParent hk ha he v).val =
          (broomParent hk ha he v).val + 1 := position_of_lt hplt
      left
      rw [hpv, hpp, hpval]
    · have hright : k + a ≤ v.val := by omega
      have hpv : position k a v.val = k + 1 := position_of_right hright
      have hpval := broomParent_val_of_right hk ha he v hright
      have hplt : (broomParent hk ha he v).val < k := by omega
      have hpp : position k a (broomParent hk ha he v).val =
          (broomParent hk ha he v).val + 1 := position_of_lt hplt
      right
      rw [hpv, hpp, hpval]
      omega

lemma val_of_position_eq {k a i p : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k)
    (h : position k a i = p) : i = p - 1 := by
  by_cases hik : i < k
  · rw [position_of_lt hik] at h
    omega
  · by_cases hia : i < k + a
    · rw [position_of_mid (by omega) hia] at h
      omega
    · rw [position_of_right (by omega)] at h
      omega

lemma broom_adj_parent_of_lt {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) {u v : Fin n}
    (hadj : (broom n k a).Adj u v) (hlt : u.val < v.val) :
    broomParent hk ha he v = u := by
  apply Fin.ext
  have hupper := position_le_top k a u.val
  by_cases hvk : v.val < k
  · have huk : u.val < k := by omega
    have hpu := position_of_lt (k := k) (a := a) huk
    have hpv := position_of_lt (k := k) (a := a) hvk
    rw [broomParent_val_of_lt hk ha he v hvk]
    rcases hadj with h | h <;> omega
  · by_cases hvmid : v.val < k + a
    · have hpv : position k a v.val = 0 := position_of_mid (by omega) hvmid
      have hpu : position k a u.val = 1 := by
        rcases hadj with h | h
        · omega
        · omega
      have huval : u.val = 1 - 1 :=
        val_of_position_eq (k := k) (a := a) (p := 1) (by omega) (by omega) hpu
      rw [broomParent_val_of_mid hk ha he v (by omega) hvmid, huval]
    · have hright : k + a ≤ v.val := by omega
      have hpv : position k a v.val = k + 1 := position_of_right hright
      have hpu : position k a u.val = k := by
        rcases hadj with h | h
        · omega
        · omega
      have huval : u.val = k - 1 :=
        val_of_position_eq (k := k) (a := a) (p := k) (by omega) (le_refl k) hpu
      rw [broomParent_val_of_right hk ha he v hright, huval]

theorem broom_exists {n k a : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a)
    (he : k + 2 * a = n) :
    ∃ G : SimpleGraph (Fin n), nonstar G ∧ BroomMetric G k a := by
  classical
  have hnpos : 0 < n := by omega
  let G := broom n k a
  let root : Fin n := ⟨0, hnpos⟩
  have hmetric : BroomMetric G k a := broom_metric hk ha he
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨root, ?_⟩
    intro v
    by_cases hrv : root = v
    · subst v
      exact SimpleGraph.Reachable.refl root
    · by_cases hpos : position k a root.val = position k a v.val
      · obtain ⟨W, _⟩ := exists_walk_pos_eq_of_ne hk ha he hrv hpos
        exact ⟨W⟩
      · rcases lt_or_gt_of_ne hpos with hlt | hgt
        · obtain ⟨W, _⟩ := exists_walk_up hk ha he hlt
          exact ⟨W⟩
        · obtain ⟨W, _⟩ := exists_walk_up hk ha he (u := v) (v := root) hgt
          exact ⟨W.reverse⟩
  let f : {v : Fin n // v ≠ root} → G.edgeSet := fun v =>
    ⟨s(v.1, broomParent hk ha he v.1), by
      rw [SimpleGraph.mem_edgeSet]
      have hv0 : v.1.val ≠ 0 := by
        intro hval
        apply v.2
        apply Fin.ext
        simpa [root] using hval
      exact broom_adj_parent hk ha he v.1 hv0⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsym : s(x.1, broomParent hk ha he x.1) =
        s(y.1, broomParent hk ha he y.1) := congrArg Subtype.val hxy
    rw [Sym2.eq_iff] at hsym
    have hx0 : x.1.val ≠ 0 := by
      intro hval
      apply x.2
      apply Fin.ext
      simpa [root] using hval
    have hy0 : y.1.val ≠ 0 := by
      intro hval
      apply y.2
      apply Fin.ext
      simpa [root] using hval
    have hxlt := broomParent_val_lt hk ha he x.1 hx0
    have hylt := broomParent_val_lt hk ha he y.1 hy0
    rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      omega
  have hf_surj : Function.Surjective f := by
    rintro ⟨e, he_mem⟩
    induction e using Sym2.ind with
    | _ u v =>
        have hadj : G.Adj u v := (SimpleGraph.mem_edgeSet (G := G)).mp he_mem
        have hneval : u.val ≠ v.val := by
          intro hval
          exact hadj.ne (Fin.ext hval)
        rcases lt_or_gt_of_ne hneval with hlt | hgt
        · have hpar : broomParent hk ha he v = u :=
            broom_adj_parent_of_lt hk ha he hadj hlt
          have hv0 : v.val ≠ 0 := by omega
          have hvroot : v ≠ root := by
            intro hveq
            have hval0 : v.val = 0 := by
              have := congrArg Fin.val hveq
              simpa [root] using this
            omega
          let x : {v : Fin n // v ≠ root} := ⟨v, hvroot⟩
          refine ⟨x, ?_⟩
          apply Subtype.ext
          dsimp [f, x]
          rw [hpar]
          exact Sym2.eq_swap
        · have hpar : broomParent hk ha he u = v :=
            broom_adj_parent_of_lt hk ha he hadj.symm hgt
          have hu0 : u.val ≠ 0 := by omega
          have huroot : u ≠ root := by
            intro hueq
            have hval0 : u.val = 0 := by
              have := congrArg Fin.val hueq
              simpa [root] using this
            omega
          let x : {v : Fin n // v ≠ root} := ⟨u, huroot⟩
          refine ⟨x, ?_⟩
          apply Subtype.ext
          dsimp [f, x]
          rw [hpar]
  let equiv : {v : Fin n // v ≠ root} ≃ G.edgeSet :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hsub : Fintype.card {v : Fin n // v ≠ root} + 1 = n := by
    have hcard : Fintype.card {v : Fin n // v ≠ root} = n - 1 := by
      have h := Fintype.card_subtype_compl (α := Fin n)
        (p := fun x => x = root)
      rw [Fintype.card_fin, Fintype.card_subtype_eq root] at h
      exact h
    rw [hcard]
    omega
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rw [← Fintype.card_congr equiv]
    simpa using hsub
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, hcard⟩
  have hnotstar : ¬ ∃ r : Fin n, ∀ v : Fin n, v ≠ r → G.Adj r v := by
    rintro ⟨r, hr⟩
    have hpcases : position k a r.val = 0 ∨ position k a r.val = 1 ∨
        2 ≤ position k a r.val := by omega
    rcases hpcases with hp0 | hp1 | hp2
    · let v : Fin n := ⟨1, by omega⟩
      have hvpos : position k a v.val = 2 := by
        dsimp [v]
        rw [position_of_lt (k := k) (a := a) (by omega)]
      have hne : v ≠ r := by
        intro hvr
        have hrv : position k a r.val = 2 := by
          rw [← hvr]
          exact hvpos
        omega
      have hnotadj : ¬ G.Adj r v := by
        intro hadj
        rcases hadj with h | h
        · rw [hp0, hvpos] at h
          omega
        · rw [hp0, hvpos] at h
          omega
      exact hnotadj (hr v hne)
    · let v : Fin n := ⟨2, by omega⟩
      have hvpos : position k a v.val = 3 := by
        dsimp [v]
        rw [position_of_lt (k := k) (a := a) (by omega)]
      have hne : v ≠ r := by
        intro hvr
        have hrv : position k a r.val = 3 := by
          rw [← hvr]
          exact hvpos
        omega
      have hnotadj : ¬ G.Adj r v := by
        intro hadj
        rcases hadj with h | h
        · rw [hp1, hvpos] at h
          omega
        · rw [hp1, hvpos] at h
          omega
      exact hnotadj (hr v hne)
    · let v : Fin n := ⟨k, by omega⟩
      have hvpos : position k a v.val = 0 := by
        dsimp [v]
        exact position_of_mid (k := k) (a := a) (le_refl k) (by omega)
      have hne : v ≠ r := by
        intro hvr
        have hrv : position k a r.val = 0 := by
          rw [← hvr]
          exact hvpos
        omega
      have hnotadj : ¬ G.Adj r v := by
        intro hadj
        rcases hadj with h | h
        · rw [hvpos] at h
          omega
        · rw [hvpos] at h
          omega
      exact hnotadj (hr v hne)
  refine ⟨G, ⟨htree, hnotstar⟩, hmetric⟩

end StarThreshold
