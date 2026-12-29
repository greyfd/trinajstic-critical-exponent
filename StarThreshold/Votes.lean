import StarThreshold.Geometry
open Finset SimpleGraph
noncomputable section
namespace StarThreshold

private lemma card_fin_filter_lt (n m : ℕ) (hm : m ≤ n) :
    ((univ.filter (fun i : Fin n => i.val < m)).card) = m := by
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hm]

private lemma card_fin_filter_ge_lt (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    ((univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)).card) = hi - lo := by
  let s : Finset (Fin n) := univ.filter (fun i : Fin n => i.val < hi)
  have hs : s.card = hi := card_fin_filter_lt n hi hhi
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := s) (p := fun i : Fin n => lo ≤ i.val)
  have hset1 : s.filter (fun i : Fin n => lo ≤ i.val) =
      univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi) := by
    ext i
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ⟨h.2, h.1⟩
    · intro h; exact ⟨h.2, h.1⟩
  have hset2 : s.filter (fun i : Fin n => ¬ lo ≤ i.val) =
      univ.filter (fun i : Fin n => i.val < lo) := by
    ext i
    simp only [s, mem_filter, mem_univ, true_and, not_le]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨lt_of_lt_of_le h hlo, h⟩
  rw [hset1, hset2, hs, card_fin_filter_lt n lo (le_trans hlo hhi)] at hsplit
  omega

private lemma card_fin_filter_ge (n lo : ℕ) (hlo : lo ≤ n) :
    ((univ.filter (fun i : Fin n => lo ≤ i.val)).card) = n - lo := by
  have hset : univ.filter (fun i : Fin n => lo ≤ i.val) =
      univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < n) := by
    apply Finset.filter_congr
    intro i _
    constructor
    · intro h; exact ⟨h, i.isLt⟩
    · intro h; exact h.1
  rw [hset, card_fin_filter_ge_lt n lo n hlo (le_refl n)]

private lemma card_fin_filter_ge_lt_ne (n lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (v : Fin n) (hvlo : lo ≤ v.val) (hvhi : v.val < hi) :
    ((univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ i ≠ v)).card)
      = hi - lo - 1 := by
  let s : Finset (Fin n) := univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)
  have hset : univ.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi ∧ i ≠ v) = s.erase v := by
    ext i
    simp only [s, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨h1,h2,h3⟩; exact ⟨h3,h1,h2⟩
    · rintro ⟨h3,h1,h2⟩; exact ⟨h1,h2,h3⟩
  rw [hset, Finset.card_erase_of_mem]
  · rw [card_fin_filter_ge_lt n lo hi hlo hhi]
  · simp [s, hvlo, hvhi]

private lemma card_filter_or_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    (univ.filter (fun x => P x ∨ Q x)).card =
      (univ.filter P).card + (univ.filter Q).card := by
  rw [Finset.filter_or]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_filter]
  intro x _ hP hQ
  exact hdisj x ⟨hP, hQ⟩

private lemma card_filter_or3_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hPQ : ∀ x, ¬ (P x ∧ Q x)) (hPR : ∀ x, ¬ (P x ∧ R x))
    (hQR : ∀ x, ¬ (Q x ∧ R x)) :
    (univ.filter (fun x => P x ∨ Q x ∨ R x)).card =
      (univ.filter P).card + (univ.filter Q).card + (univ.filter R).card := by
  rw [card_filter_or_disjoint P (fun x => Q x ∨ R x)]
  · rw [card_filter_or_disjoint Q R hQR]
    omega
  · intro x hx
    rcases hx with ⟨hP, hQ | hR⟩
    · exact hPQ x ⟨hP, hQ⟩
    · exact hPR x ⟨hP, hR⟩

private lemma dist_path_path {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {x y : Fin n} (hx : x.val < k) (hy : y.val < k) :
    G.dist x y = (x.val - y.val) + (y.val - x.val) := by
  have hpx : position k a x.val = x.val + 1 := by simp [position, hx]
  have hpy : position k a y.val = y.val + 1 := by simp [position, hy]
  by_cases hxy : x = y
  · subst y
    simp
  · have hpne : position k a x.val ≠ position k a y.val := by
      rw [hpx, hpy]; omega
    rw [hG x y, if_neg hxy, if_neg hpne, hpx, hpy]
    omega

private lemma dist_left_path {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {w x : Fin n} (hw : k ≤ w.val) (hwlt : w.val < k + a) (hx : x.val < k) :
    G.dist w x = x.val + 1 := by
  have hne : w ≠ x := by intro h; subst h; omega
  have hpw : position k a w.val = 0 := by
    simp [position, show ¬ w.val < k by omega, hwlt]
  have hpx : position k a x.val = x.val + 1 := by
    simp [position, hx]
  have hpne : position k a w.val ≠ position k a x.val := by
    rw [hpw, hpx]; omega
  rw [hG w x, if_neg hne, if_neg hpne, hpw, hpx]
  simp

private lemma dist_right_path {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {w x : Fin n} (hw : k + a ≤ w.val) (hx : x.val < k) :
    G.dist w x = k - x.val := by
  have hne : w ≠ x := by intro h; subst h; omega
  have hpw : position k a w.val = k + 1 := by
    simp [position, show ¬ w.val < k by omega, show ¬ w.val < k + a by omega]
  have hpx : position k a x.val = x.val + 1 := by
    simp [position, hx]
  have hpne : position k a w.val ≠ position k a x.val := by
    rw [hpw, hpx]; omega
  rw [hG w x, if_neg hne, if_neg hpne, hpw, hpx]
  omega

private lemma dist_left_left {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {u v : Fin n} (hu : k ≤ u.val) (hult : u.val < k + a)
    (hv : k ≤ v.val) (hvlt : v.val < k + a) :
    G.dist u v = if u = v then 0 else 2 := by
  by_cases huv : u = v
  · simp [huv]
  · have hpu : position k a u.val = 0 := by
      simp [position, show ¬ u.val < k by omega, hult]
    have hpv : position k a v.val = 0 := by
      simp [position, show ¬ v.val < k by omega, hvlt]
    rw [hG u v]
    simp [huv, hpu, hpv]

private lemma dist_right_right {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {u v : Fin n} (hu : k + a ≤ u.val) (hv : k + a ≤ v.val) :
    G.dist u v = if u = v then 0 else 2 := by
  by_cases huv : u = v
  · simp [huv]
  · have hpu : position k a u.val = k + 1 := by
      simp [position, show ¬ u.val < k by omega, show ¬ u.val < k + a by omega]
    have hpv : position k a v.val = k + 1 := by
      simp [position, show ¬ v.val < k by omega, show ¬ v.val < k + a by omega]
    rw [hG u v]
    simp [huv, hpu, hpv]

private lemma dist_left_right {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {u v : Fin n} (hu : k ≤ u.val) (hult : u.val < k + a)
    (hv : k + a ≤ v.val) :
    G.dist u v = k + 1 := by
  have hne : u ≠ v := by intro h; subst h; omega
  have hpu : position k a u.val = 0 := by
    simp [position, show ¬ u.val < k by omega, hult]
  have hpv : position k a v.val = k + 1 := by
    simp [position, show ¬ v.val < k by omega, show ¬ v.val < k + a by omega]
  rw [hG u v]
  simp [hne, hpu, hpv]


private lemma dist_path_left {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {w x : Fin n} (hw : w.val < k) (hx : k ≤ x.val) (hxlt : x.val < k + a) :
    G.dist w x = w.val + 1 := by
  rw [SimpleGraph.dist_comm, dist_left_path hG hx hxlt hw]

private lemma dist_path_right {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {w x : Fin n} (hw : w.val < k) (hx : k + a ≤ x.val) :
    G.dist w x = k - w.val := by
  rw [SimpleGraph.dist_comm, dist_right_path hG hx hw]

private lemma dist_right_left {n k a : ℕ} {G : SimpleGraph (Fin n)} (hG : BroomMetric G k a)
    {w x : Fin n} (hw : k + a ≤ w.val) (hx : k ≤ x.val) (hxlt : x.val < k + a) :
    G.dist w x = k + 1 := by
  rw [SimpleGraph.dist_comm, dist_left_right hG hx hxlt hw]

def leafRatio (n k j : ℕ) : ℝ :=
  if j = 1 then 1 else if j = 2 then ((n:ℝ)+k-4)/(2*((n:ℝ)-2)) else ((k:ℝ)+1-j)/((n:ℝ)-2)

lemma path_ratio {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (he : k + 2*a = n) (hG : BroomMetric G k a)
    {u v : Fin n} (huv : u < v) (hv : v.val < k) :
    ratio G u v = |(k:ℝ)-1-u.val-v.val|/((n:ℝ)-2) := by
  have huvv : u.val < v.val := huv
  have hu_k : u.val < k := by omega
  let M := (u.val + v.val + 1) / 2
  let D := (u.val + v.val + 2) / 2
  have hMk : M ≤ k - 1 := by dsimp [M]; omega
  have hDk : D ≤ k - 1 := by dsimp [D]; omega
  have hkn : k ≤ n := by omega
  have hhan : k + a ≤ n := by omega
  have hmem_u : ∀ w : Fin n,
      (G.dist w u < G.dist w v) ↔
        (w.val < M ∨ (k ≤ w.val ∧ w.val < k + a)) := by
    intro w
    by_cases hwp : w.val < k
    · have hwu := dist_path_path hG hwp hu_k
      have hwv := dist_path_path hG hwp hv
      rw [hwu, hwv]
      have hcond : ((w.val - u.val) + (u.val - w.val) <
          (w.val - v.val) + (v.val - w.val)) ↔ w.val < M := by
        dsimp [M]; omega
      rw [hcond]
      constructor
      · intro h; left; exact h
      · intro h
        rcases h with h1 | h2
        · exact h1
        · omega
    · by_cases hwl : w.val < k + a
      · have hkw : k ≤ w.val := by omega
        have hwu := dist_left_path hG hkw hwl hu_k
        have hwv := dist_left_path hG hkw hwl hv
        rw [hwu, hwv]
        have htrue : u.val + 1 < v.val + 1 := by omega
        constructor
        · intro _; right; exact ⟨hkw, hwl⟩
        · intro _; exact htrue
      · have hkr : k + a ≤ w.val := by omega
        have hwu := dist_right_path hG hkr hu_k
        have hwv := dist_right_path hG hkr hv
        rw [hwu, hwv]
        have hfalse : ¬ k - u.val < k - v.val := by omega
        constructor
        · intro h; exact absurd h hfalse
        · intro h; rcases h with h1 | h2 <;> omega
  have hmem_v : ∀ w : Fin n,
      (G.dist w v < G.dist w u) ↔
        ((D ≤ w.val ∧ w.val < k) ∨ k + a ≤ w.val) := by
    intro w
    by_cases hwp : w.val < k
    · have hwu := dist_path_path hG hwp hu_k
      have hwv := dist_path_path hG hwp hv
      rw [hwv, hwu]
      have hcond : ((w.val - v.val) + (v.val - w.val) <
          (w.val - u.val) + (u.val - w.val)) ↔ D ≤ w.val := by
        dsimp [D]; omega
      rw [hcond]
      constructor
      · intro h; left; exact ⟨h, hwp⟩
      · intro h
        rcases h with h1 | h2
        · exact h1.1
        · omega
    · by_cases hwl : w.val < k + a
      · have hkw : k ≤ w.val := by omega
        have hwu := dist_left_path hG hkw hwl hu_k
        have hwv := dist_left_path hG hkw hwl hv
        rw [hwv, hwu]
        have hfalse : ¬ v.val + 1 < u.val + 1 := by omega
        constructor
        · intro h; exact absurd h hfalse
        · intro h; rcases h with h1 | h2 <;> omega
      · have hkr : k + a ≤ w.val := by omega
        have hwu := dist_right_path hG hkr hu_k
        have hwv := dist_right_path hG hkr hv
        rw [hwv, hwu]
        have htrue : k - v.val < k - u.val := by omega
        constructor
        · intro _; right; exact hkr
        · intro _; exact htrue
  have hSu : (closer G u v).card = M + a := by
    have hcongr : closer G u v =
        univ.filter (fun w : Fin n => w.val < M ∨ (k ≤ w.val ∧ w.val < k + a)) := by
      unfold closer
      apply Finset.filter_congr
      intro w _
      exact hmem_u w
    rw [hcongr, card_filter_or_disjoint]
    · rw [card_fin_filter_lt n M (by omega)]
      rw [card_fin_filter_ge_lt n k (k + a) (by omega) hhan]
      omega
    · intro w
      omega
  have hSv : (closer G v u).card = (k - D) + a := by
    have hcongr : closer G v u =
        univ.filter (fun w : Fin n => (D ≤ w.val ∧ w.val < k) ∨ k + a ≤ w.val) := by
      unfold closer
      apply Finset.filter_congr
      intro w _
      exact hmem_v w
    rw [hcongr, card_filter_or_disjoint]
    · rw [card_fin_filter_ge_lt n D k (by omega) hkn]
      rw [card_fin_filter_ge n (k + a) hhan]
      omega
    · intro w
      omega
  have hMD : M + D = u.val + v.val + 1 := by
    dsimp [M, D]; omega
  have hnum : ((M + a : ℕ) : ℝ) - (((k - D) + a : ℕ) : ℝ) =
      -((k:ℝ) - 1 - u.val - v.val) := by
    have hDle : D ≤ k := by omega
    have hcastMD : (M : ℝ) + (D : ℝ) = (u.val : ℝ) + (v.val : ℝ) + 1 := by
      exact_mod_cast hMD
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hDle]
    linarith
  unfold ratio
  rw [hSu, hSv, hnum, abs_neg]

lemma leaves_ratio {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (he : k + 2*a = n) (hG : BroomMetric G k a)
    {u v : Fin n} (huv : u < v) (hu : k ≤ u.val) :
    ratio G u v = 0 := by
  have huvv : u.val < v.val := huv
  have hv : k ≤ v.val := by omega
  have hkn : k ≤ n := by omega
  have hhan : k + a ≤ n := by omega
  have hk_pos : 0 < k := by omega
  by_cases hvleft : v.val < k + a
  · -- both left leaves
    have huleft : u.val < k + a := by omega
    have hmem_u : ∀ w : Fin n,
        (G.dist w u < G.dist w v) ↔ w = u := by
      intro w
      by_cases hwp : w.val < k
      · have hwu := dist_path_left hG hwp hu huleft
        have hwv := dist_path_left hG hwp hv hvleft
        rw [hwu, hwv]
        constructor
        · intro h; omega
        · intro h; subst h; omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_left hG hkw hwl hu huleft
          have hwv := dist_left_left hG hkw hwl hv hvleft
          rw [hwu, hwv]
          by_cases hwu_eq : w = u
          · rw [hwu_eq]
            simp [ (ne_of_lt huv : u ≠ v) ]
          · by_cases hwv_eq : w = v
            · rw [hwv_eq]
              simp [ (ne_of_lt huv).symm ]
            · simp [hwu_eq, hwv_eq]
        · have hwr : k + a ≤ w.val := by omega
          have hwu := dist_right_left hG hwr hu huleft
          have hwv := dist_right_left hG hwr hv hvleft
          rw [hwu, hwv]
          constructor
          · intro h; omega
          · intro h; subst h; omega
    have hmem_v : ∀ w : Fin n,
        (G.dist w v < G.dist w u) ↔ w = v := by
      intro w
      by_cases hwp : w.val < k
      · have hwu := dist_path_left hG hwp hu huleft
        have hwv := dist_path_left hG hwp hv hvleft
        rw [hwv, hwu]
        constructor
        · intro h; omega
        · intro h; subst h; omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_left hG hkw hwl hu huleft
          have hwv := dist_left_left hG hkw hwl hv hvleft
          rw [hwv, hwu]
          by_cases hwv_eq : w = v
          · rw [hwv_eq]
            simp [ (ne_of_lt huv).symm ]
          · by_cases hwu_eq : w = u
            · rw [hwu_eq]
              simp [ (ne_of_lt huv : u ≠ v) ]
            · simp [hwv_eq, hwu_eq]
        · have hwr : k + a ≤ w.val := by omega
          have hwu := dist_right_left hG hwr hu huleft
          have hwv := dist_right_left hG hwr hv hvleft
          rw [hwv, hwu]
          constructor
          · intro h; omega
          · intro h; subst h; omega
    have hcard_u : (closer G u v).card = 1 := by
      have hset : closer G u v = univ.filter (fun w : Fin n => w = u) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_u w
      rw [hset]
      have hsingle : univ.filter (fun w : Fin n => w = u) = {u} := by
        ext w; simp
      rw [hsingle, card_singleton]
    have hcard_v : (closer G v u).card = 1 := by
      have hset : closer G v u = univ.filter (fun w : Fin n => w = v) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_v w
      rw [hset]
      have hsingle : univ.filter (fun w : Fin n => w = v) = {v} := by
        ext w; simp
      rw [hsingle, card_singleton]
    unfold ratio
    rw [hcard_u, hcard_v]
    simp
  · have hvright : k + a ≤ v.val := by omega
    by_cases huleft : u.val < k + a
    · -- opposite sides
      have hmem_u : ∀ w : Fin n,
          (G.dist w u < G.dist w v) ↔
            (w.val < k / 2 ∨ (k ≤ w.val ∧ w.val < k + a)) := by
        intro w
        by_cases hwp : w.val < k
        · have hwu := dist_path_left hG hwp hu huleft
          have hwv := dist_path_right hG hwp hvright
          rw [hwu, hwv]
          have hcond : w.val + 1 < k - w.val ↔ w.val < k / 2 := by omega
          rw [hcond]
          constructor
          · intro h; left; exact h
          · intro h; rcases h with h1 | h2
            · exact h1
            · omega
        · by_cases hwl : w.val < k + a
          · have hkw : k ≤ w.val := by omega
            have hwu := dist_left_left hG hkw hwl hu huleft
            have hwv := dist_left_right hG hkw hwl hvright
            rw [hwu, hwv]
            have hlt : (if w = u then 0 else 2) < k + 1 := by
              split_ifs <;> omega
            constructor
            · intro _; right; exact ⟨hkw, hwl⟩
            · intro _; exact hlt
          · have hwr : k + a ≤ w.val := by omega
            have hwu := dist_right_left hG hwr hu huleft
            have hwv := dist_right_right hG hwr hvright
            rw [hwu, hwv]
            have hfalse : ¬ k + 1 < (if w = v then 0 else 2) := by
              split_ifs <;> omega
            constructor
            · intro h; exact absurd h hfalse
            · intro h; rcases h with h1 | h2 <;> omega
      have hmem_v : ∀ w : Fin n,
          (G.dist w v < G.dist w u) ↔
            (((k + 1) / 2) ≤ w.val ∧ w.val < k ∨ k + a ≤ w.val) := by
        intro w
        by_cases hwp : w.val < k
        · have hwu := dist_path_left hG hwp hu huleft
          have hwv := dist_path_right hG hwp hvright
          rw [hwv, hwu]
          have hcond : k - w.val < w.val + 1 ↔ (k + 1) / 2 ≤ w.val := by omega
          rw [hcond]
          constructor
          · intro h; left; exact ⟨h, hwp⟩
          · intro h; rcases h with h1 | h2
            · exact h1.1
            · omega
        · by_cases hwl : w.val < k + a
          · have hkw : k ≤ w.val := by omega
            have hwu := dist_left_left hG hkw hwl hu huleft
            have hwv := dist_left_right hG hkw hwl hvright
            rw [hwv, hwu]
            have hfalse : ¬ k + 1 < (if w = u then 0 else 2) := by
              split_ifs <;> omega
            constructor
            · intro h; exact absurd h hfalse
            · intro h; rcases h with h1 | h2 <;> omega
          · have hwr : k + a ≤ w.val := by omega
            have hwu := dist_right_left hG hwr hu huleft
            have hwv := dist_right_right hG hwr hvright
            rw [hwv, hwu]
            have hlt : (if w = v then 0 else 2) < k + 1 := by
              split_ifs <;> omega
            constructor
            · intro _; right; exact hwr
            · intro _; exact hlt
      have hSu : (closer G u v).card = k / 2 + a := by
        have hcongr : closer G u v =
            univ.filter (fun w : Fin n =>
              w.val < k / 2 ∨ (k ≤ w.val ∧ w.val < k + a)) := by
          unfold closer
          apply Finset.filter_congr
          intro w _
          exact hmem_u w
        rw [hcongr, card_filter_or_disjoint]
        · rw [card_fin_filter_lt n (k / 2) (by omega)]
          rw [card_fin_filter_ge_lt n k (k + a) (by omega) hhan]
          omega
        · intro w; omega
      have hSv : (closer G v u).card = (k - (k + 1) / 2) + a := by
        have hcongr : closer G v u =
            univ.filter (fun w : Fin n =>
              ((k + 1) / 2 ≤ w.val ∧ w.val < k) ∨ k + a ≤ w.val) := by
          unfold closer
          apply Finset.filter_congr
          intro w _
          exact hmem_v w
        rw [hcongr, card_filter_or_disjoint]
        · rw [card_fin_filter_ge_lt n ((k + 1) / 2) k (by omega) hkn]
          rw [card_fin_filter_ge n (k + a) hhan]
          omega
        · intro w; omega
      have hcards : k / 2 + a = (k - (k + 1) / 2) + a := by omega
      unfold ratio
      rw [hSu, hSv, hcards]
      simp
    · -- both right leaves
      have huright : k + a ≤ u.val := by omega
      have hmem_u : ∀ w : Fin n,
          (G.dist w u < G.dist w v) ↔ w = u := by
        intro w
        by_cases hwp : w.val < k
        · have hwu := dist_path_right hG hwp huright
          have hwv := dist_path_right hG hwp hvright
          rw [hwu, hwv]
          constructor
          · intro h; omega
          · intro h; subst h; omega
        · by_cases hwl : w.val < k + a
          · have hkw : k ≤ w.val := by omega
            have hwu := dist_left_right hG hkw hwl huright
            have hwv := dist_left_right hG hkw hwl hvright
            rw [hwu, hwv]
            constructor
            · intro h; omega
            · intro h; subst h; omega
          · have hwr : k + a ≤ w.val := by omega
            have hwu := dist_right_right hG hwr huright
            have hwv := dist_right_right hG hwr hvright
            rw [hwu, hwv]
            by_cases hwu_eq : w = u
            · rw [hwu_eq]
              simp [ (ne_of_lt huv : u ≠ v) ]
            · by_cases hwv_eq : w = v
              · rw [hwv_eq]
                simp [ (ne_of_lt huv).symm ]
              · simp [hwu_eq, hwv_eq]
      have hmem_v : ∀ w : Fin n,
          (G.dist w v < G.dist w u) ↔ w = v := by
        intro w
        by_cases hwp : w.val < k
        · have hwu := dist_path_right hG hwp huright
          have hwv := dist_path_right hG hwp hvright
          rw [hwv, hwu]
          constructor
          · intro h; omega
          · intro h; subst h; omega
        · by_cases hwl : w.val < k + a
          · have hkw : k ≤ w.val := by omega
            have hwu := dist_left_right hG hkw hwl huright
            have hwv := dist_left_right hG hkw hwl hvright
            rw [hwv, hwu]
            constructor
            · intro h; omega
            · intro h; subst h; omega
          · have hwr : k + a ≤ w.val := by omega
            have hwu := dist_right_right hG hwr huright
            have hwv := dist_right_right hG hwr hvright
            rw [hwv, hwu]
            by_cases hwv_eq : w = v
            · rw [hwv_eq]
              simp [ (ne_of_lt huv).symm ]
            · by_cases hwu_eq : w = u
              · rw [hwu_eq]
                simp [ (ne_of_lt huv : u ≠ v) ]
              · simp [hwv_eq, hwu_eq]
      have hcard_u : (closer G u v).card = 1 := by
        have hset : closer G u v = univ.filter (fun w : Fin n => w = u) := by
          unfold closer
          apply Finset.filter_congr
          intro w _
          exact hmem_u w
        rw [hset]
        have hsingle : univ.filter (fun w : Fin n => w = u) = {u} := by
          ext w; simp
        rw [hsingle, card_singleton]
      have hcard_v : (closer G v u).card = 1 := by
        have hset : closer G v u = univ.filter (fun w : Fin n => w = v) := by
          unfold closer
          apply Finset.filter_congr
          intro w _
          exact hmem_v w
        rw [hset]
        have hsingle : univ.filter (fun w : Fin n => w = v) = {v} := by
          ext w; simp
        rw [hsingle, card_singleton]
      unfold ratio
      rw [hcard_u, hcard_v]
      simp


lemma mixed_ratio {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (he : k + 2*a = n) (hG : BroomMetric G k a)
    {u v : Fin n} (huv : u < v) (hu : u.val < k) (hv : k ≤ v.val) :
    ratio G u v = leafRatio n k (if v.val < k + a then u.val+1 else k-u.val) := by
  have huvv : u.val < v.val := huv
  have hkn : k ≤ n := by omega
  have hhan : k + a ≤ n := by omega
  have hk5 : 5 ≤ n := by omega
  have hn2pos : (0 : ℝ) < (n:ℝ) - 2 := by
    have : (5:ℝ) ≤ n := by exact_mod_cast hk5
    linarith
  have hdne : (n:ℝ) - 2 ≠ 0 := ne_of_gt hn2pos
  by_cases hvleft : v.val < k + a
  · -- v is a left leaf
    let i := u.val
    let A := (i + 1) / 2
    have hi_lt : i < k := hu
    have hAle : A ≤ k := by dsimp [A]; omega
    have hmem_u : ∀ w : Fin n,
        (G.dist w u < G.dist w v) ↔
          ((A ≤ w.val ∧ w.val < k) ∨ k + a ≤ w.val ∨
            (i = 0 ∧ k ≤ w.val ∧ w.val < k + a ∧ w ≠ v)) := by
      intro w
      by_cases hwp : w.val < k
      · have hwu := dist_path_path hG hwp hu
        have hwv := dist_path_left hG hwp hv hvleft
        rw [hwu, hwv]
        have hcond : (w.val - i) + (i - w.val) < w.val + 1 ↔ A ≤ w.val := by
          dsimp [A]; omega
        rw [hcond]
        constructor
        · intro h; left; exact ⟨h, hwp⟩
        · intro h; rcases h with h1 | h2 | h3
          · exact h1.1
          · omega
          · omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_path hG hkw hwl hu
          have hwv := dist_left_left hG hkw hwl hv hvleft
          rw [hwu, hwv]
          have hcond : i + 1 < (if w = v then 0 else 2) ↔ (i = 0 ∧ w ≠ v) := by
            by_cases hwv_eq : w = v
            · simp [hwv_eq]
            · simp [hwv_eq]
          rw [hcond]
          constructor
          · rintro ⟨hi0, hwv_ne⟩
            right; right; exact ⟨hi0, hkw, hwl, hwv_ne⟩
          · intro h; rcases h with h1 | h2 | h3
            · omega
            · omega
            · exact ⟨h3.1, h3.2.2.2⟩
        · have hkr : k + a ≤ w.val := by omega
          have hwu := dist_right_path hG hkr hu
          have hwv := dist_right_left hG hkr hv hvleft
          rw [hwu, hwv]
          constructor
          · intro _; right; left; exact hkr
          · intro _; omega
    have hmem_v : ∀ w : Fin n,
        (G.dist w v < G.dist w u) ↔
          (w.val < i / 2 ∨ (k ≤ w.val ∧ w.val < k + a ∧ (w = v ∨ 2 ≤ i))) := by
      intro w
      by_cases hwp : w.val < k
      · have hwu := dist_path_path hG hwp hu
        have hwv := dist_path_left hG hwp hv hvleft
        rw [hwv, hwu]
        have hcond : w.val + 1 < (w.val - i) + (i - w.val) ↔ w.val < i / 2 := by
          omega
        rw [hcond]
        constructor
        · intro h; left; exact h
        · intro h; rcases h with h1 | h2
          · exact h1
          · omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_path hG hkw hwl hu
          have hwv := dist_left_left hG hkw hwl hv hvleft
          rw [hwv, hwu]
          have hcond : (if w = v then 0 else 2) < i + 1 ↔ (w = v ∨ 2 ≤ i) := by
            by_cases hwv_eq : w = v
            · simp [hwv_eq]
            · simp [hwv_eq]
          rw [hcond]
          constructor
          · intro h; right; exact ⟨hkw, hwl, h⟩
          · intro h; rcases h with h1 | h2
            · have hkw' : k ≤ w.val := hkw
              exact absurd hkw' (by omega)
            · exact h2.2.2
        · have hkr : k + a ≤ w.val := by omega
          have hwu := dist_right_path hG hkr hu
          have hwv := dist_right_left hG hkr hv hvleft
          rw [hwv, hwu]
          constructor
          · intro h; omega
          · intro h
            rcases h with h1 | h2
            · omega
            · omega
    let P : Fin n → Prop := fun w => A ≤ w.val ∧ w.val < k
    let Q : Fin n → Prop := fun w => k + a ≤ w.val
    let R : Fin n → Prop := fun w => i = 0 ∧ k ≤ w.val ∧ w.val < k + a ∧ w ≠ v
    have hSu : (closer G u v).card = (k - A) + a + (if i = 0 then a - 1 else 0) := by
      have hcongr : closer G u v =
          univ.filter (fun w : Fin n => P w ∨ Q w ∨ R w) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_u w
      have hPcard : (univ.filter P).card = k - A := by
        calc
          (univ.filter P).card = (univ.filter (fun w : Fin n => A ≤ w.val ∧ w.val < k)).card := by rfl
          _ = k - A := card_fin_filter_ge_lt n A k hAle hkn
      have hQcard : (univ.filter Q).card = a := by
        calc
          (univ.filter Q).card = (univ.filter (fun w : Fin n => k + a ≤ w.val)).card := by rfl
          _ = n - (k + a) := card_fin_filter_ge n (k + a) hhan
          _ = a := by omega
      have hRcard : (univ.filter R).card = if i = 0 then a - 1 else 0 := by
        by_cases hi0 : i = 0
        · rw [if_pos hi0]
          have hReq : univ.filter R =
              univ.filter (fun w : Fin n => k ≤ w.val ∧ w.val < k + a ∧ w ≠ v) := by
            apply Finset.filter_congr
            intro w _
            simp [R, hi0]
          rw [hReq, card_fin_filter_ge_lt_ne n k (k + a) (by omega) hhan v hv hvleft]
          omega
        · rw [if_neg hi0]
          have hempty : univ.filter R = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro w hw
            simp only [mem_filter, mem_univ, true_and, R] at hw
            exact hi0 hw.1
          rw [hempty]
          simp
      rw [hcongr, card_filter_or3_disjoint P Q R]
      · rw [hPcard, hQcard, hRcard]
      · intro w; simp only [P, Q]; omega
      · intro w; simp only [P, R]; omega
      · intro w; simp only [Q, R]; omega
    let P2 : Fin n → Prop := fun w => w.val < i / 2
    let Q2 : Fin n → Prop := fun w => k ≤ w.val ∧ w.val < k + a ∧ (w = v ∨ 2 ≤ i)
    have hSv : (closer G v u).card = i / 2 + (if 2 ≤ i then a else 1) := by
      have hcongr : closer G v u =
          univ.filter (fun w : Fin n => P2 w ∨ Q2 w) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_v w
      have hP2card : (univ.filter P2).card = i / 2 := by
        calc
          (univ.filter P2).card = (univ.filter (fun w : Fin n => w.val < i / 2)).card := by rfl
          _ = i / 2 := card_fin_filter_lt n (i / 2) (by omega)
      have hQ2card : (univ.filter Q2).card = if 2 ≤ i then a else 1 := by
        by_cases h2 : 2 ≤ i
        · rw [if_pos h2]
          have hQeq : univ.filter Q2 =
              univ.filter (fun w : Fin n => k ≤ w.val ∧ w.val < k + a) := by
            apply Finset.filter_congr
            intro w _
            simp [Q2, h2]
          rw [hQeq, card_fin_filter_ge_lt n k (k + a) (by omega) hhan]
          omega
        · rw [if_neg h2]
          have hQeq : univ.filter Q2 = univ.filter (fun w : Fin n => w = v) := by
            apply Finset.filter_congr
            intro w _
            constructor
            · rintro ⟨_, _, h | h⟩
              · exact h
              · omega
            · intro h
              rw [h]
              exact ⟨hv, hvleft, Or.inl rfl⟩
          rw [hQeq]
          have hsingle : univ.filter (fun w : Fin n => w = v) = {v} := by
            ext w; simp
          rw [hsingle, card_singleton]
      rw [hcongr, card_filter_or_disjoint P2 Q2]
      · rw [hP2card, hQ2card]
      · intro w; simp only [P2, Q2]; omega
    by_cases hi0 : i = 0
    · -- j = 1
      have hSu_n : (closer G u v).card = n - 1 := by
        rw [hSu]
        have hA0 : A = 0 := by dsimp [A, hi0]; omega
        rw [hA0, if_pos hi0]
        omega
      have hSv_n : (closer G v u).card = 1 := by
        rw [hSv]
        have hni : ¬ 2 ≤ i := by omega
        rw [if_neg hni]
        have : i / 2 = 0 := by omega
        rw [this]
      have hnum : ((n - 1 : ℕ) : ℝ) - (1 : ℕ) = (n : ℝ) - 2 := by
        have hn1 : 1 ≤ n := by omega
        push_cast [Nat.cast_sub hn1]
        ring
      unfold ratio
      rw [hSu_n, hSv_n]
      rw [hnum, abs_of_pos hn2pos, div_self hdne]
      unfold leafRatio
      have hif : (if v.val < k + a then u.val + 1 else k - u.val) = 1 := by
        rw [if_pos hvleft]
        dsimp [i] at hi0
        omega
      rw [hif]
      simp
    · by_cases hi1 : i = 1
      · -- j = 2
        have hSu_n : (closer G u v).card = k - 1 + a := by
          rw [hSu]
          have hA1 : A = 1 := by dsimp [A, hi1]; omega
          rw [hA1, if_neg hi0]
          omega
        have hSv_n : (closer G v u).card = 1 := by
          rw [hSv]
          have hni : ¬ 2 ≤ i := by omega
          rw [if_neg hni]
          have : i / 2 = 0 := by omega
          rw [this]
        have hcast1 : ((k - 1 + a : ℕ) : ℝ) = (k : ℝ) - 1 + (a : ℝ) := by
          have hk1 : 1 ≤ k := by omega
          push_cast [Nat.cast_sub hk1]
          ring
        have hncast : (n : ℝ) = (k : ℝ) + 2 * (a : ℝ) := by
          have he' : (n : ℝ) = (k : ℝ) + 2 * (a : ℝ) := by
            exact_mod_cast he.symm
          exact he'
        have hnum : ((k - 1 + a : ℕ) : ℝ) - (1 : ℕ) = ((n : ℝ) + k - 4) / 2 := by
          rw [hcast1, hncast]
          ring_nf
        have hnonneg : 0 ≤ ((n : ℝ) + k - 4) / 2 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hk5
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        unfold ratio
        rw [hSu_n, hSv_n]
        rw [hnum, abs_of_nonneg hnonneg]
        unfold leafRatio
        have hif : (if v.val < k + a then u.val + 1 else k - u.val) = 2 := by
          rw [if_pos hvleft]
          dsimp [i] at hi1
          omega
        rw [hif]
        norm_num
        rw [div_div]
      · -- j >= 3
        have hi2 : 2 ≤ i := by omega
        have hSu_n : (closer G u v).card = k - A + a := by
          rw [hSu, if_neg hi0]
          omega
        have hSv_n : (closer G v u).card = i / 2 + a := by
          rw [hSv, if_pos hi2]
        have hAdiv : A + i / 2 = i := by dsimp [A]; omega
        have hAle_k : A ≤ k := hAle
        have hcast1 : ((k - A + a : ℕ) : ℝ) = (k : ℝ) - (A : ℝ) + (a : ℝ) := by
          push_cast [Nat.cast_sub hAle_k]
          ring
        have hcast2 : ((i / 2 + a : ℕ) : ℝ) = ((i / 2 : ℕ) : ℝ) + (a : ℝ) := by
          push_cast
          ring
        have hcastA : (A : ℝ) + ((i / 2 : ℕ) : ℝ) = (i : ℝ) := by
          exact_mod_cast hAdiv
        have hnum : ((k - A + a : ℕ) : ℝ) - ((i / 2 + a : ℕ) : ℝ) =
            (k : ℝ) - (i : ℝ) := by
          rw [hcast1, hcast2]
          linarith
        have hpos : 0 < (k : ℝ) - (i : ℝ) := by
          have : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi_lt
          linarith
        unfold ratio
        rw [hSu_n, hSv_n]
        rw [hnum, abs_of_pos hpos]
        unfold leafRatio
        have hif : (if v.val < k + a then u.val + 1 else k - u.val) = i + 1 := by
          rw [if_pos hvleft]
        rw [hif]
        have hj1 : i + 1 ≠ 1 := by omega
        have hj2 : i + 1 ≠ 2 := by omega
        rw [if_neg hj1, if_neg hj2]
        congr 1
        dsimp [i]
        push_cast
        ring
  · -- v is a right leaf
    have hvright : k + a ≤ v.val := by omega
    let i := u.val
    let B := (i + k + 1) / 2
    let L := (i + k) / 2 + 1
    have hi_lt : i < k := hu
    have hBle : B ≤ k := by dsimp [B]; omega
    have hLle : L ≤ k := by dsimp [L]; omega
    have hmem_u : ∀ w : Fin n,
        (G.dist w u < G.dist w v) ↔
          (w.val < B ∨ (k ≤ w.val ∧ w.val < k + a) ∨
            (i = k - 1 ∧ k + a ≤ w.val ∧ w ≠ v)) := by
      intro w
      by_cases hwp : w.val < k
      · have hwu := dist_path_path hG hwp hu
        have hwv := dist_path_right hG hwp hvright
        rw [hwu, hwv]
        have hcond : (w.val - i) + (i - w.val) < k - w.val ↔ w.val < B := by
          dsimp [B]; omega
        rw [hcond]
        constructor
        · intro h; left; exact h
        · intro h; rcases h with h1 | h2 | h3
          · exact h1
          · omega
          · omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_path hG hkw hwl hu
          have hwv := dist_left_right hG hkw hwl hvright
          rw [hwu, hwv]
          constructor
          · intro _; right; left; exact ⟨hkw, hwl⟩
          · intro _; omega
        · have hkr : k + a ≤ w.val := by omega
          have hwu := dist_right_path hG hkr hu
          have hwv := dist_right_right hG hkr hvright
          rw [hwu, hwv]
          have hcond : k - i < (if w = v then 0 else 2) ↔ (i = k - 1 ∧ w ≠ v) := by
            by_cases hwv_eq : w = v
            · simp [hwv_eq]
            · simp [hwv_eq]; omega
          rw [hcond]
          constructor
          · rintro ⟨hik, hwv_ne⟩
            right; right; exact ⟨hik, hkr, hwv_ne⟩
          · intro h; rcases h with h1 | h2 | h3
            · omega
            · omega
            · exact ⟨h3.1, h3.2.2⟩
    have hmem_v : ∀ w : Fin n,
        (G.dist w v < G.dist w u) ↔
          ((L ≤ w.val ∧ w.val < k) ∨
            (k + a ≤ w.val ∧ (w = v ∨ i + 3 ≤ k))) := by
      intro w
      by_cases hwp : w.val < k
      · have hwv := dist_path_right hG hwp hvright
        have hwu := dist_path_path hG hwp hu
        rw [hwv, hwu]
        have hcond : k - w.val < (w.val - i) + (i - w.val) ↔ L ≤ w.val := by
          dsimp [L]; omega
        rw [hcond]
        constructor
        · intro h; left; exact ⟨h, hwp⟩
        · intro h; rcases h with h1 | h2
          · exact h1.1
          · omega
      · by_cases hwl : w.val < k + a
        · have hkw : k ≤ w.val := by omega
          have hwu := dist_left_path hG hkw hwl hu
          have hwv := dist_left_right hG hkw hwl hvright
          rw [hwv, hwu]
          constructor
          · intro h; omega
          · intro h; rcases h with h1 | h2 <;> omega
        · have hkr : k + a ≤ w.val := by omega
          have hwu := dist_right_path hG hkr hu
          have hwv := dist_right_right hG hkr hvright
          rw [hwv, hwu]
          have hcond : (if w = v then 0 else 2) < k - i ↔ (w = v ∨ i + 3 ≤ k) := by
            by_cases hwv_eq : w = v
            · have hki : 0 < k - i := by omega
              simp [hwv_eq, hki]
            · simp [hwv_eq]; omega
          rw [hcond]
          constructor
          · intro h; right; exact ⟨hkr, h⟩
          · intro h; rcases h with h1 | h2
            · omega
            · exact h2.2
    let P : Fin n → Prop := fun w => w.val < B
    let Q : Fin n → Prop := fun w => k ≤ w.val ∧ w.val < k + a
    let R : Fin n → Prop := fun w => i = k - 1 ∧ k + a ≤ w.val ∧ w ≠ v
    have hSu : (closer G u v).card = B + a + (if i = k - 1 then a - 1 else 0) := by
      have hcongr : closer G u v =
          univ.filter (fun w : Fin n => P w ∨ Q w ∨ R w) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_u w
      have hPcard : (univ.filter P).card = B := by
        calc
          (univ.filter P).card = (univ.filter (fun w : Fin n => w.val < B)).card := by rfl
          _ = B := card_fin_filter_lt n B (by omega)
      have hQcard : (univ.filter Q).card = a := by
        calc
          (univ.filter Q).card = (univ.filter (fun w : Fin n => k ≤ w.val ∧ w.val < k + a)).card := by rfl
          _ = k + a - k := card_fin_filter_ge_lt n k (k + a) (by omega) hhan
          _ = a := by omega
      have hRcard : (univ.filter R).card = if i = k - 1 then a - 1 else 0 := by
        by_cases hi_last : i = k - 1
        · rw [if_pos hi_last]
          have hReq : univ.filter R =
              univ.filter (fun w : Fin n => k + a ≤ w.val ∧ w.val < n ∧ w ≠ v) := by
            apply Finset.filter_congr
            intro w _
            simp [R, hi_last, w.isLt]
          rw [hReq, card_fin_filter_ge_lt_ne n (k + a) n (by omega) (le_refl n)
            v hvright v.isLt]
          omega
        · rw [if_neg hi_last]
          have hempty : univ.filter R = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro w hw
            simp only [mem_filter, mem_univ, true_and, R] at hw
            exact hi_last hw.1
          rw [hempty]
          simp
      rw [hcongr, card_filter_or3_disjoint P Q R]
      · rw [hPcard, hQcard, hRcard]
      · intro w; simp only [P, Q]; omega
      · intro w; simp only [P, R]; omega
      · intro w; simp only [Q, R]; omega
    let P2 : Fin n → Prop := fun w => L ≤ w.val ∧ w.val < k
    let Q2 : Fin n → Prop := fun w => k + a ≤ w.val ∧ (w = v ∨ i + 3 ≤ k)
    have hSv : (closer G v u).card = (k - L) + (if i + 3 ≤ k then a else 1) := by
      have hcongr : closer G v u =
          univ.filter (fun w : Fin n => P2 w ∨ Q2 w) := by
        unfold closer
        apply Finset.filter_congr
        intro w _
        exact hmem_v w
      have hP2card : (univ.filter P2).card = k - L := by
        calc
          (univ.filter P2).card = (univ.filter (fun w : Fin n => L ≤ w.val ∧ w.val < k)).card := by rfl
          _ = k - L := card_fin_filter_ge_lt n L k hLle hkn
      have hQ2card : (univ.filter Q2).card = if i + 3 ≤ k then a else 1 := by
        by_cases hfar : i + 3 ≤ k
        · rw [if_pos hfar]
          have hQeq : univ.filter Q2 =
              univ.filter (fun w : Fin n => k + a ≤ w.val) := by
            apply Finset.filter_congr
            intro w _
            simp [Q2, hfar]
          rw [hQeq, card_fin_filter_ge n (k + a) hhan]
          omega
        · rw [if_neg hfar]
          have hQeq : univ.filter Q2 = univ.filter (fun w : Fin n => w = v) := by
            apply Finset.filter_congr
            intro w _
            constructor
            · rintro ⟨_, h | h⟩
              · exact h
              · omega
            · intro h
              rw [h]
              exact ⟨hvright, Or.inl rfl⟩
          rw [hQeq]
          have hsingle : univ.filter (fun w : Fin n => w = v) = {v} := by
            ext w; simp
          rw [hsingle, card_singleton]
      rw [hcongr, card_filter_or_disjoint P2 Q2]
      · rw [hP2card, hQ2card]
      · intro w; simp only [P2, Q2]; omega
    have hif : (if v.val < k + a then u.val + 1 else k - u.val) = k - i := by
      rw [if_neg hvleft]
    by_cases hi_last : i = k - 1
    · -- j = 1
      have hSu_n : (closer G u v).card = n - 1 := by
        rw [hSu]
        have hBk : B = k := by dsimp [B]; omega
        rw [hBk, if_pos hi_last]
        omega
      have hSv_n : (closer G v u).card = 1 := by
        rw [hSv]
        have hLk : L = k := by dsimp [L]; omega
        have hnot : ¬ i + 3 ≤ k := by omega
        rw [hLk, if_neg hnot]
        have : k - k = 0 := Nat.sub_self k
        rw [this]
      have hnum : ((n - 1 : ℕ) : ℝ) - (1 : ℕ) = (n : ℝ) - 2 := by
        have hn1 : 1 ≤ n := by omega
        push_cast [Nat.cast_sub hn1]
        ring
      unfold ratio
      rw [hSu_n, hSv_n]
      rw [hnum, abs_of_pos hn2pos, div_self hdne]
      unfold leafRatio
      rw [hif]
      have hj1 : k - i = 1 := by omega
      rw [if_pos hj1]
    · by_cases hi_prev : i = k - 2
      · -- j = 2
        have hSu_n : (closer G u v).card = k - 1 + a := by
          rw [hSu]
          have hBk : B = k - 1 := by dsimp [B]; omega
          rw [hBk, if_neg hi_last]
          omega
        have hSv_n : (closer G v u).card = 1 := by
          rw [hSv]
          have hLk : L = k := by dsimp [L]; omega
          have hnot : ¬ i + 3 ≤ k := by omega
          rw [hLk, if_neg hnot]
          have : k - k = 0 := Nat.sub_self k
          rw [this]
        have hcast1 : ((k - 1 + a : ℕ) : ℝ) = (k : ℝ) - 1 + (a : ℝ) := by
          have hk1 : 1 ≤ k := by omega
          push_cast [Nat.cast_sub hk1]
          ring
        have hncast : (n : ℝ) = (k : ℝ) + 2 * (a : ℝ) := by
          exact_mod_cast he.symm
        have hnum : ((k - 1 + a : ℕ) : ℝ) - (1 : ℕ) = ((n : ℝ) + k - 4) / 2 := by
          rw [hcast1, hncast]
          ring_nf
        have hnonneg : 0 ≤ ((n : ℝ) + k - 4) / 2 := by
          have : (5 : ℝ) ≤ n := by exact_mod_cast hk5
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        unfold ratio
        rw [hSu_n, hSv_n]
        rw [hnum, abs_of_nonneg hnonneg]
        unfold leafRatio
        rw [hif]
        have hj1 : k - i ≠ 1 := by omega
        have hj2 : k - i = 2 := by omega
        rw [if_neg hj1, if_pos hj2]
        rw [div_div]
      · -- j >= 3
        have hfar : i + 3 ≤ k := by omega
        have hSu_n : (closer G u v).card = B + a := by
          rw [hSu, if_neg hi_last]
          simp
        have hSv_n : (closer G v u).card = k - L + a := by
          rw [hSv, if_pos hfar]
        have hBL : B + L = i + k + 1 := by dsimp [B, L]; omega
        have hcast1 : ((B + a : ℕ) : ℝ) = (B : ℝ) + (a : ℝ) := by
          push_cast; ring
        have hcast2 : ((k - L + a : ℕ) : ℝ) = (k : ℝ) - (L : ℝ) + (a : ℝ) := by
          push_cast [Nat.cast_sub hLle]
          ring
        have hcastBL : (B : ℝ) + (L : ℝ) = (i : ℝ) + (k : ℝ) + 1 := by
          exact_mod_cast hBL
        have hnum : ((B + a : ℕ) : ℝ) - ((k - L + a : ℕ) : ℝ) =
            (i : ℝ) + 1 := by
          rw [hcast1, hcast2]
          linarith
        have hpos : 0 < (i : ℝ) + 1 := by positivity
        unfold ratio
        rw [hSu_n, hSv_n]
        rw [hnum, abs_of_pos hpos]
        unfold leafRatio
        rw [hif]
        have hj1 : k - i ≠ 1 := by omega
        have hj2 : k - i ≠ 2 := by omega
        rw [if_neg hj1, if_neg hj2]
        congr 1
        have hki : (k - i : ℕ) = k - i := rfl
        rw [Nat.cast_sub (le_of_lt hi_lt)]
        ring

end StarThreshold
