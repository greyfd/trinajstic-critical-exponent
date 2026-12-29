import StarThreshold.Branch
import StarThreshold.Sums

open Finset Real
noncomputable section
namespace StarThreshold
namespace Branch

variable {V : Type*} [Fintype V] (T : Branch V)

/-- Lower bound on the contribution of long pairs from a chain of large subtrees. -/
theorem long_bound {n p : ℝ} (hp : 3 ≤ p) (hn : 2 < n)
    (hb : (Fintype.card V : ℝ) ≤ n / 2)
    (K : ℝ) (hK : K = ((T.large n p).card : ℝ)) (hk : 4 ≤ K) :
    cutoff p * n/2 * (((2*K-4)^(p+1) - (K-1)^(p+1)) / (p+1) / n^p) ≤ T.longCost n p := by
  classical
  have hp0 : 0 < p := by linarith
  have hn0 : 0 < n := by linarith
  have hcutpos : 0 < cutoff p := by
    unfold cutoff
    rw [sub_pos, div_lt_one (by positivity : (0:ℝ) < p^2)]
    nlinarith
  have hcut_half : (1/2 : ℝ) < cutoff p := by
    have hdiv : 1 / p^2 < 1/2 := by
      rw [div_lt_iff₀ (by positivity : (0:ℝ) < p^2)]
      nlinarith
    unfold cutoff
    linarith
  let L := T.large n p
  have memL : ∀ v, v ∈ L ↔ cutoff p * n / 2 < T.size v := by
    intro v
    simp [L, Branch.large]
  have hcard : 4 ≤ L.card := by
    have h4R : (4:ℝ) ≤ (L.card : ℝ) := by linarith
    exact_mod_cast h4R
  have hlarge_inter : ∀ u ∈ L, ∀ v ∈ L, ∃ z, z ∈ T.sub u ∧ z ∈ T.sub v := by
    intro u hu v hv
    by_contra h
    have hdisj : Disjoint (T.sub u) (T.sub v) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      exact h ⟨z, hzu, hzv⟩
    have hsum_le :
        ((T.sub u).card : ℝ) + ((T.sub v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      calc
        ((T.sub u).card : ℝ) + ((T.sub v).card : ℝ)
            = ((T.sub u ∪ T.sub v).card : ℝ) := by
              rw [Finset.card_union_of_disjoint hdisj]
              push_cast
              ring
        _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ _
    have huR : cutoff p * n / 2 < ((T.sub u).card : ℝ) := by
      simpa [Branch.size] using (memL u).mp hu
    have hvR : cutoff p * n / 2 < ((T.sub v).card : ℝ) := by
      simpa [Branch.size] using (memL v).mp hv
    have hcn : (1/2) * n < cutoff p * n := by
      exact mul_lt_mul_of_pos_right hcut_half hn0
    have hle_n : ((T.sub u).card : ℝ) + ((T.sub v).card : ℝ) ≤ n / 2 :=
      hsum_le.trans hb
    linarith
  have hcomp : ∀ u ∈ L, ∀ v ∈ L, u ∈ T.sub v ∨ v ∈ T.sub u := by
    intro u hu v hv
    obtain ⟨z, hzu, hzv⟩ := hlarge_inter u hu v hv
    exact T.comparable hzu hzv
  have hdepth_inj_large : ∀ u ∈ L, ∀ v ∈ L, T.depth u = T.depth v → u = v := by
    intro u hu v hv he
    obtain ⟨z, hzu, hzv⟩ := hlarge_inter u hu v hv
    exact T.depth_inj hzu hzv he
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega : 0 < L.card)
  obtain ⟨w, hwL, hwmax⟩ := Finset.exists_max_image L (fun v => T.depth v) hLne
  have hwbig : cutoff p * n / 2 < T.size w := (memL w).mp hwL
  have hw_depth : L.card ≤ T.depth w := by
    let f : V → ℕ := fun v => T.depth v
    have hinj : Set.InjOn f (L : Set V) := by
      intro u hu v hv he
      exact hdepth_inj_large u hu v hv he
    have himg : (L.image f).card = L.card := Finset.card_image_of_injOn hinj
    have hsub : L.image f ⊆ Finset.Icc 1 (T.depth w) := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨v, hv, rfl⟩ := hd
      exact Finset.mem_Icc.mpr ⟨T.depth_pos v, hwmax v hv⟩
    have hle := Finset.card_le_card hsub
    rw [himg, Nat.card_Icc] at hle
    omega
  let s := Finset.Ico (L.card - 1) (2 * L.card - 4)
  have hanc : ∀ t ∈ s, ∃ u, w ∈ T.sub u ∧ T.depth u = t + 2 - L.card := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    let i := t + 2 - L.card
    have hi1 : 1 ≤ i := by
      dsimp [i]
      omega
    have hi_le : i ≤ T.depth w := by
      dsimp [i]
      omega
    obtain ⟨u, hwu, hdu⟩ := T.above w i hi1 hi_le
    exact ⟨u, hwu, by simpa [i] using hdu⟩
  have hanc' : ∀ t : ℕ, ∃ u, t ∈ s → w ∈ T.sub u ∧ T.depth u = t + 2 - L.card := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨u, hu⟩ := hanc t ht
      exact ⟨u, fun _ => hu⟩
    · exact ⟨w, fun h => by contradiction⟩
  choose u hu using hanc'
  have hinj_u : Set.InjOn u (s : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    have h1 := (hu t1 ht1).2
    have h2 := (hu t2 ht2).2
    rw [heq] at h1
    have ht1m := Finset.mem_Ico.mp ht1
    have ht2m := Finset.mem_Ico.mp ht2
    omega
  have hsub_far : ∀ t ∈ s, T.sub w ⊆ T.far (u t) := by
    intro t ht z hz
    have hwu : w ∈ T.sub (u t) := (hu t ht).1
    have hzsub : z ∈ T.sub (u t) := T.nested hwu hz
    have hz_dep : T.depth w ≤ T.depth z := T.depth_mono hz
    have hdu : T.depth (u t) = t + 2 - L.card := (hu t ht).2
    have ht_m := Finset.mem_Ico.mp ht
    rw [Branch.far, Finset.mem_filter]
    refine ⟨hzsub, ?_⟩
    omega
  have hweight_ge : ∀ t ∈ s, ∀ z ∈ T.sub w,
      (((t : ℝ) + 1) / n)^p ≤ T.weight n p (u t) z := by
    intro t ht z hz
    have hdu := (hu t ht).2
    have hz_dep : T.depth w ≤ T.depth z := T.depth_mono hz
    have ht_m := Finset.mem_Ico.mp ht
    have hnat : t + 1 ≤ T.depth (u t) + T.depth z - 1 := by omega
    have hsum1 : 1 ≤ T.depth (u t) + T.depth z := by omega
    have hreal : (t : ℝ) + 1 ≤ (T.depth (u t) : ℝ) + (T.depth z : ℝ) - 1 := by
      have hcast : ((T.depth (u t) + T.depth z - 1 : ℕ) : ℝ) =
          (T.depth (u t) : ℝ) + (T.depth z : ℝ) - 1 := by
        rw [Nat.cast_sub hsum1]
        push_cast
        ring
      rw [← hcast]
      exact_mod_cast hnat
    have hmax : (t : ℝ) + 1 ≤
        max (n - 2 * T.size (u t)) ((T.depth (u t) : ℝ) + (T.depth z : ℝ) - 1) :=
      le_max_of_le_right hreal
    have hbase : (((t : ℝ) + 1) / n) ≤
        max (n - 2 * T.size (u t)) ((T.depth (u t) : ℝ) + (T.depth z : ℝ) - 1) / n :=
      div_le_div_of_nonneg_right hmax hn0.le
    have hnonneg : 0 ≤ ((t : ℝ) + 1) / n := by positivity
    unfold Branch.weight
    exact Real.rpow_le_rpow hnonneg hbase hp0.le
  have hrow : ∀ t ∈ s,
      (cutoff p * n / 2) * (((t : ℝ) + 1) / n)^p ≤
        ∑ z ∈ T.sub w, T.weight n p (u t) z := by
    intro t ht
    have hterm_nonneg : 0 ≤ (((t : ℝ) + 1) / n)^p := by positivity
    calc
      (cutoff p * n / 2) * (((t : ℝ) + 1) / n)^p
          ≤ (T.size w) * (((t : ℝ) + 1) / n)^p := by
            exact mul_le_mul_of_nonneg_right hwbig.le hterm_nonneg
      _ = ∑ _z ∈ T.sub w, (((t : ℝ) + 1) / n)^p := by
            rw [Finset.sum_const, nsmul_eq_mul, Branch.size]
      _ ≤ ∑ z ∈ T.sub w, T.weight n p (u t) z := by
            exact Finset.sum_le_sum fun z hz => hweight_ge t ht z hz
  have hsum_lower :
      (cutoff p * n / 2) * (∑ t ∈ s, (((t : ℝ) + 1) / n)^p)
        ≤ ∑ t ∈ s, ∑ z ∈ T.sub w, T.weight n p (u t) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hrow
  have hsum_image :
      ∑ t ∈ s, ∑ z ∈ T.sub w, T.weight n p (u t) z
        = ∑ v ∈ s.image u, ∑ z ∈ T.sub w, T.weight n p v z := by
    exact (Finset.sum_image (s := s) (g := u)
      (f := fun v => ∑ z ∈ T.sub w, T.weight n p v z) hinj_u).symm
  have hfar_bound :
      ∑ v ∈ s.image u, ∑ z ∈ T.sub w, T.weight n p v z
        ≤ ∑ v ∈ s.image u, ∑ z ∈ T.far v, T.weight n p v z := by
    apply Finset.sum_le_sum
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_far t ht) (by
      intro z hz hznot
      exact T.weight_nonneg hn0 p (u t) z)
  have htotal_bound :
      ∑ v ∈ s.image u, ∑ z ∈ T.far v, T.weight n p v z ≤ T.longCost n p := by
    rw [Branch.longCost]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro v hv hvnot
      exact Finset.sum_nonneg fun z hz => T.weight_nonneg hn0 p v z)
  have hpow_eq :
      ∑ t ∈ s, (((t : ℝ) + 1) / n)^p
        = (∑ t ∈ s, ((t : ℝ) + 1)^p) / n^p := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    exact Real.div_rpow (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1) hn0.le p
  let a : ℕ := L.card - 1
  let b : ℕ := 2 * L.card - 4
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hS : (((b : ℕ) : ℝ)^(p+1) - ((a : ℕ) : ℝ)^(p+1)) / (p+1)
      ≤ ∑ t ∈ s, ((t : ℝ) + 1)^p := by
    have hint := StarThreshold.integral_le_sum_succ_rpow a b hab p hp0
    simpa [s, a, b] using hint
  have hnpow_pos : 0 < n^p := Real.rpow_pos_of_pos hn0 p
  have hSdiv :
      ((((b : ℕ) : ℝ)^(p+1) - ((a : ℕ) : ℝ)^(p+1)) / (p+1)) / n^p
        ≤ (∑ t ∈ s, ((t : ℝ) + 1)^p) / n^p :=
    div_le_div_of_nonneg_right hS hnpow_pos.le
  have hfactor_pos : 0 < cutoff p * n / 2 := by
    exact div_pos (mul_pos hcutpos hn0) (by norm_num)
  have hb_cast : ((b : ℕ) : ℝ) = 2 * (L.card : ℝ) - 4 := by
    dsimp [b]
    rw [Nat.cast_sub (by omega : 4 ≤ 2 * L.card)]
    push_cast
    ring
  have ha_cast : ((a : ℕ) : ℝ) = (L.card : ℝ) - 1 := by
    dsimp [a]
    rw [Nat.cast_sub (by omega : 1 ≤ L.card)]
    push_cast
    ring
  have hmult := mul_le_mul_of_nonneg_left hSdiv hfactor_pos.le
  rw [hb_cast, ha_cast] at hmult
  have hkey :
      cutoff p * n / 2 *
        (((2 * (L.card : ℝ) - 4)^(p+1) - ((L.card : ℝ) - 1)^(p+1)) /
          (p+1) / n^p) ≤ T.longCost n p := by
    calc
      cutoff p * n / 2 *
          (((2 * (L.card : ℝ) - 4)^(p+1) - ((L.card : ℝ) - 1)^(p+1)) /
            (p+1) / n^p)
          ≤ cutoff p * n / 2 * ((∑ t ∈ s, ((t : ℝ) + 1)^p) / n^p) := hmult
      _ = cutoff p * n / 2 * (∑ t ∈ s, (((t : ℝ) + 1) / n)^p) := by
            rw [hpow_eq]
      _ ≤ ∑ t ∈ s, ∑ z ∈ T.sub w, T.weight n p (u t) z := hsum_lower
      _ = ∑ v ∈ s.image u, ∑ z ∈ T.sub w, T.weight n p v z := hsum_image
      _ ≤ ∑ v ∈ s.image u, ∑ z ∈ T.far v, T.weight n p v z := hfar_bound
      _ ≤ T.longCost n p := htotal_bound
  have hKL : K = (L.card : ℝ) := by simpa [L] using hK
  rw [hKL]
  exact hkey

end Branch
end StarThreshold
