import StarThreshold.Competitor
import StarThreshold.Votes

/-! Sum the distance imbalances of path pairs, leaf pairs and mixed pairs. -/

open Finset Real
noncomputable section
namespace StarThreshold

private lemma sum_fin_lt {n : ℕ} (F : ℕ → ℝ) {j : ℕ} (hj : j < n) :
    (∑ u : Fin n, if u < (⟨j, hj⟩ : Fin n) then F u.val else 0)
      = ∑ i ∈ range j, F i := by
  rw [Finset.sum_fin_eq_sum_range (fun u : Fin n =>
    if u < (⟨j, hj⟩ : Fin n) then F u.val else 0)]
  have h1 : (∑ i ∈ range n,
      (if hi : i < n then
        (if (⟨i, hi⟩ : Fin n) < (⟨j, hj⟩ : Fin n) then F i else 0)
      else 0))
      = ∑ i ∈ range n, if i < j then F i else 0 := by
    apply sum_congr rfl
    intro i hi
    have hi' : i < n := mem_range.mp hi
    simp [hi', Fin.lt_def]
  rw [h1]
  rw [← Finset.sum_filter]
  have hfilter : (range n).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨lt_trans h hj, h⟩
  rw [hfilter]

private lemma mixed_sum {n k : ℕ} (hn : 2 < n) (hk : 3 ≤ k) {p : ℝ} :
    (∑ i ∈ range k, (leafRatio n k (i + 1)) ^ p) =
      1 + (((n:ℝ)+k-4)/(2*((n:ℝ)-2)))^p +
        (∑ t ∈ Ico 1 (k-1), (t:ℝ)^p) / ((n:ℝ)-2)^p := by
  have hd : 0 ≤ (n:ℝ)-2 := by
    have : (2:ℝ) < n := by exact_mod_cast hn
    linarith
  let f : ℕ → ℝ := fun i => (leafRatio n k (i + 1)) ^ p
  have hsum : (∑ i ∈ range k, f i)
      = ∑ x ∈ range 2, f x + ∑ x ∈ range (k - 2), f (2 + x) := by
    have h := Finset.sum_range_add f 2 (k - 2)
    rwa [show 2 + (k - 2) = k by omega] at h
  change (∑ i ∈ range k, f i) = _
  rw [hsum]
  have hfirst : (∑ x ∈ range 2, f x)
      = 1 + (((n:ℝ)+k-4)/(2*((n:ℝ)-2)))^p := by
    dsimp [f]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [leafRatio, Real.one_rpow]
  rw [hfirst]
  have hsecond : (∑ x ∈ range (k - 2), f (2 + x))
      = (∑ t ∈ Ico 1 (k-1), (t:ℝ)^p) / ((n:ℝ)-2)^p := by
    have hterm : ∀ x ∈ range (k - 2),
        f (2 + x) = (((k - 2 - x : ℕ) : ℝ)^p) / ((n:ℝ)-2)^p := by
      intro x hx
      have hx' : x < k - 2 := mem_range.mp hx
      dsimp [f]
      have hne1 : 2 + x + 1 ≠ 1 := by omega
      have hne2 : 2 + x + 1 ≠ 2 := by omega
      rw [leafRatio, if_neg hne1, if_neg hne2]
      have hnum : ((k:ℝ) + 1 - (2 + x + 1 : ℕ)) = ((k - 2 - x : ℕ) : ℝ) := by
        have hcast : (k : ℝ) = ((k - 2 - x : ℕ) : ℝ) + (x : ℝ) + 2 := by
          have : (k : ℕ) = (k - 2 - x) + x + 2 := by omega
          exact_mod_cast this
        rw [hcast]; push_cast; ring
      rw [hnum, Real.div_rpow (by positivity) hd]
    rw [sum_congr rfl hterm]
    have hrefl := Finset.sum_range_reflect (fun t : ℕ => (((t + 1 : ℕ) : ℝ)^p) / ((n:ℝ)-2)^p) (k - 2)
    have harg : ∑ x ∈ range (k - 2),
        (((k - 2 - x : ℕ) : ℝ)^p) / ((n:ℝ)-2)^p
        = ∑ x ∈ range (k - 2),
        (((((k - 2 - 1 - x) + 1 : ℕ) : ℝ))^p) / ((n:ℝ)-2)^p := by
      apply sum_congr rfl
      intro x hx
      have hx' : x < k - 2 := mem_range.mp hx
      have heq : (k - 2 - 1 - x) + 1 = k - 2 - x := by omega
      rw [heq]
    rw [harg, hrefl]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← sum_div]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range (fun t : ℕ => (t:ℝ)^p) 1 (k-1)]
    rw [show k - 1 - 1 = k - 2 by omega]
    apply sum_congr rfl
    intro t ht
    push_cast
    congr 1
    ring
  rw [hsecond]

private lemma mixed_reflect (n k : ℕ) {p : ℝ} :
    (∑ i ∈ range k, (leafRatio n k (k - i)) ^ p)
      = ∑ i ∈ range k, (leafRatio n k (i + 1)) ^ p := by
  let f : ℕ → ℝ := fun t => (leafRatio n k (t + 1)) ^ p
  have h := Finset.sum_range_reflect f k
  have hargs : (∑ i ∈ range k, (leafRatio n k (k - i)) ^ p)
      = ∑ i ∈ range k, f (k - 1 - i) := by
    apply sum_congr rfl
    intro i hi
    have hi' : i < k := mem_range.mp hi
    dsimp [f]
    have heq : k - 1 - i + 1 = k - i := by omega
    rw [heq]
  rw [hargs, h]

private lemma path_inner {n k : ℕ} {G : SimpleGraph (Fin n)}
    (path : ∀ {u v : Fin n}, u < v → v.val < k →
      ratio G u v = |(k:ℝ)-1-u.val-v.val|/((n:ℝ)-2))
    {j : ℕ} (hj : j < k) (hjn : j < n) {p : ℝ} :
    (∑ u : Fin n, if u < (⟨j, hjn⟩ : Fin n)
        then (ratio G u (⟨j, hjn⟩ : Fin n))^p else 0)
      = ∑ i ∈ range j, (|(k:ℝ)-1-i-j|/((n:ℝ)-2))^p := by
  let v : Fin n := ⟨j, hjn⟩
  let F : ℕ → ℝ := fun i =>
    if hi : i < n then (ratio G (⟨i, hi⟩ : Fin n) v)^p else 0
  have hlhs : (∑ u : Fin n, if u < v then (ratio G u v)^p else 0)
      = ∑ u : Fin n, if u < v then F u.val else 0 := by
    apply sum_congr rfl
    intro u hu
    dsimp [F]
    by_cases huv : u < v
    · simp [huv, u.isLt]
    · simp [huv]
  have hv : v = (⟨j, hjn⟩ : Fin n) := rfl
  rw [← hv]
  change (∑ u : Fin n, if u < v then (ratio G u v)^p else 0) = _
  rw [hlhs, sum_fin_lt F hjn]
  apply sum_congr rfl
  intro i hi
  have hi' : i < j := mem_range.mp hi
  have hin : i < n := lt_trans hi' hjn
  dsimp [F]
  rw [dif_pos hin]
  have hilt : (⟨i, hin⟩ : Fin n) < v := by
    dsimp [v]
    simp [Fin.lt_def, hi']
  rw [path hilt hj]

private lemma leaf_inner {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (leaves_eq : ∀ {u v : Fin n}, u < v → k ≤ u.val → ratio G u v = 0)
    (mixed : ∀ {u v : Fin n}, u < v → u.val < k → k ≤ v.val →
      ratio G u v = leafRatio n k (if v.val < k+a then u.val+1 else k-u.val))
    {j : ℕ} (hkj : k ≤ j) (hjn : j < n) {p : ℝ} (hp : 0 < p) :
    (∑ u : Fin n, if u < (⟨j, hjn⟩ : Fin n)
        then (ratio G u (⟨j, hjn⟩ : Fin n))^p else 0)
      = ∑ i ∈ range k,
        (leafRatio n k (if j < k+a then i+1 else k-i))^p := by
  let v : Fin n := ⟨j, hjn⟩
  let F : ℕ → ℝ := fun i =>
    if hi : i < n then (ratio G (⟨i, hi⟩ : Fin n) v)^p else 0
  have hlhs : (∑ u : Fin n, if u < v then (ratio G u v)^p else 0)
      = ∑ u : Fin n, if u < v then F u.val else 0 := by
    apply sum_congr rfl
    intro u hu
    dsimp [F]
    by_cases huv : u < v
    · simp [huv, u.isLt]
    · simp [huv]
  have hv : v = (⟨j, hjn⟩ : Fin n) := rfl
  rw [← hv]
  change (∑ u : Fin n, if u < v then (ratio G u v)^p else 0) = _
  rw [hlhs, sum_fin_lt F hjn]
  have hsplit : (∑ i ∈ range j, F i)
      = ∑ i ∈ range k, F i + ∑ x ∈ range (j - k), F (k + x) := by
    have h := Finset.sum_range_add F k (j - k)
    rwa [show k + (j - k) = j by omega] at h
  rw [hsplit]
  have hsecond : (∑ x ∈ range (j - k), F (k + x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    have hx' : x < j - k := mem_range.mp hx
    have hkx_ge : k ≤ k + x := Nat.le_add_right k x
    have hkx_lt : k + x < j := by omega
    have hkxn : k + x < n := lt_trans hkx_lt hjn
    have hvlt : (⟨k + x, hkxn⟩ : Fin n) < v := by
      dsimp [v]
      simp [Fin.lt_def, hkx_lt]
    dsimp [F]
    rw [dif_pos hkxn]
    rw [leaves_eq hvlt hkx_ge]
    rw [Real.zero_rpow hp.ne']
  rw [hsecond, add_zero]
  apply sum_congr rfl
  intro i hi
  have hi' : i < k := mem_range.mp hi
  have hkn : k < n := lt_of_le_of_lt hkj hjn
  have hin : i < n := lt_trans hi' hkn
  dsimp [F]
  rw [dif_pos hin]
  have hiv : (⟨i, hin⟩ : Fin n) < v := by
    dsimp [v]
    simp [Fin.lt_def, lt_of_lt_of_le hi' hkj]
  have hm := mixed hiv hi' hkj
  rw [hm]

theorem broom_sum {n k a : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (he : k + 2*a = n)
    (hg : BroomMetric G k a) {p : ℝ} (hp : 0 < p) :
    score G p = broomScore n k p := by
  have path := @path_ratio n k a G hk ha he hg
  have leaves_eq := @leaves_ratio n k a G hk ha he hg
  have mixed := @mixed_ratio n k a G hk ha he hg
  have hn : 2 < n := by omega
  have hkn : k ≤ n := by omega
  have hd_le : 0 ≤ (n:ℝ)-2 := by
    have : (2:ℝ) < n := by exact_mod_cast hn
    linarith
  have hd_ne : ((n:ℝ)-2) ≠ 0 := by
    have : (2:ℝ) < n := by exact_mod_cast hn
    linarith
  let S : ℝ := ∑ i ∈ range k, (leafRatio n k (i + 1))^p
  have hS : S = 1 + (((n:ℝ)+k-4)/(2*((n:ℝ)-2)))^p +
      (∑ t ∈ Ico 1 (k-1), (t:ℝ)^p) / ((n:ℝ)-2)^p :=
    mixed_sum hn hk
  have hscore : score G p =
      ∑ v : Fin n, ∑ u : Fin n, if u < v then (ratio G u v)^p else 0 := by
    unfold score
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hn0 : 0 < n := by omega
  let fv : ℕ → Fin n := fun j => if h : j < n then ⟨j, h⟩ else ⟨0, hn0⟩
  let F : ℕ → ℝ := fun j =>
    if hj : j < n then
      ∑ u : Fin n, if u < fv j then (ratio G u (fv j))^p else 0
    else 0
  have hscoreNat : score G p = ∑ j ∈ range n, F j := by
    rw [hscore, Finset.sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    have hjlt := mem_range.mp hj
    dsimp [F, fv]
    simp [hjlt]
  have hsplit : (∑ j ∈ range n, F j) =
      (∑ j ∈ range k, F j) + (∑ x ∈ range a, F (k+x)) +
        (∑ y ∈ range a, F (k+a+y)) := by
    have h1 := Finset.sum_range_add F k (2*a)
    rw [he] at h1
    have h2 := Finset.sum_range_add (fun x => F (k+x)) a a
    have h2' : (∑ x ∈ range (2*a), F (k+x)) =
        (∑ x ∈ range a, F (k+x)) + (∑ y ∈ range a, F (k+a+y)) := by
      have h2a : a + a = 2*a := by omega
      rw [h2a] at h2
      rw [h2]
      congr 1
      apply sum_congr rfl
      intro y hy
      rw [Nat.add_assoc]
    rw [h1, h2']
    abel
  have hPath : (∑ j ∈ range k, F j) = pathPairs k p / ((n:ℝ)-2)^p := by
    calc
      ∑ j ∈ range k, F j
        = ∑ j ∈ range k, ∑ i ∈ range j,
            (|(k:ℝ)-1-i-j|/((n:ℝ)-2))^p := by
          apply sum_congr rfl
          intro j hj
          have hj' : j < k := mem_range.mp hj
          have hjn : j < n := lt_of_lt_of_le hj' hkn
          dsimp [F]
          simp only [if_pos hjn]
          have hfv : fv j = (⟨j, hjn⟩ : Fin n) := by
            dsimp [fv]; simp [hjn]
          rw [hfv]
          exact path_inner path hj' hjn
      _ = ∑ j ∈ range k, ∑ i ∈ range j,
            |(k:ℝ)-1-i-j|^p / ((n:ℝ)-2)^p := by
          apply sum_congr rfl
          intro j hj
          apply sum_congr rfl
          intro i hi
          rw [Real.div_rpow (abs_nonneg _) hd_le]
      _ = (∑ j ∈ range k, ∑ i ∈ range j, |(k:ℝ)-1-i-j|^p) /
            ((n:ℝ)-2)^p := by
          simp [Finset.sum_div]
      _ = pathPairs k p / ((n:ℝ)-2)^p := by
          rfl
  have hLeft : (∑ x ∈ range a, F (k+x)) = (a:ℝ) * S := by
    have hterm : ∀ x ∈ range a, F (k+x) = S := by
      intro x hx
      have hx' : x < a := mem_range.mp hx
      have hjn : k + x < n := by omega
      dsimp [F]
      simp only [if_pos hjn]
      have hfv : fv (k+x) = (⟨k+x, hjn⟩ : Fin n) := by
        dsimp [fv]; simp [hjn]
      rw [hfv]
      rw [leaf_inner leaves_eq mixed (Nat.le_add_right k x) hjn hp]
      dsimp [S]
      have hcond : k + x < k + a := by omega
      simp [hcond]
    rw [sum_congr rfl hterm]
    simp
  have hRight : (∑ y ∈ range a, F (k+a+y)) = (a:ℝ) * S := by
    have hterm : ∀ y ∈ range a, F (k+a+y) = S := by
      intro y hy
      have hy' : y < a := mem_range.mp hy
      have hjn : k + a + y < n := by omega
      dsimp [F]
      simp only [if_pos hjn]
      have hfv : fv (k+a+y) = (⟨k+a+y, hjn⟩ : Fin n) := by
        dsimp [fv]; simp [hjn]
      rw [hfv]
      rw [leaf_inner leaves_eq mixed (by omega : k ≤ k+a+y) hjn hp]
      have hcond : ¬ (k + a + y < k + a) := by omega
      simp [hcond]
      exact mixed_reflect n k
    rw [sum_congr rfl hterm]
    simp
  have htotal : score G p =
      pathPairs k p / ((n:ℝ)-2)^p + (a:ℝ) * S + (a:ℝ) * S := by
    rw [hscoreNat, hsplit, hPath, hLeft, hRight]
  have hcast : (n:ℝ) = (k:ℝ) + 2*(a:ℝ) := by
    have := congrArg (fun x : ℕ => (x:ℝ)) he.symm
    push_cast at this
    exact this
  rw [htotal, hS]
  unfold broomScore
  have hm : ((n:ℝ) - k) = (a:ℝ) + (a:ℝ) := by linarith
  rw [hm]
  field_simp [hd_ne]
  ring

end StarThreshold
