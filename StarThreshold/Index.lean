import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The index directly from graph distances. No appeal to the existence of a unique tie
is required: we take the infimum of the positive exponents at which a non-star ties or wins. -/

open Finset Real SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} (G : SimpleGraph (Fin n))

def closer (u v : Fin n) := univ.filter fun w => G.dist w u < G.dist w v

def ratio (u v : Fin n) :=
  |((closer G u v).card:ℝ) - (closer G v u).card| / ((n:ℝ)-2)

def score (p : ℝ) := ∑ u : Fin n, ∑ v ∈ univ.filter (u < ·), (ratio G u v)^p

def nonstar : Prop := G.IsTree ∧ ¬ ∃ r, ∀ v, v ≠ r → G.Adj r v

def crossingSet (n : ℕ) : Set ℝ := {p | 0 < p ∧
  ∃ G : SimpleGraph (Fin n), nonstar G ∧ score G p ≤ (n:ℝ)-1}

def critical (n : ℕ) := sInf (crossingSet n)

lemma closer_card (hG : G.Connected) {u v : Fin n} (hne : u ≠ v) :
    1 ≤ ((closer G u v).card:ℝ) ∧ ((closer G u v).card:ℝ) < n := by
  have hu : u ∈ closer G u v := mem_filter.mpr
    ⟨mem_univ _, by rw [dist_self]; exact hG.pos_dist_of_ne hne⟩
  have hv : v ∉ closer G u v := by simp [closer]
  have hl : 1 ≤ (closer G u v).card := card_pos.mpr ⟨u, hu⟩
  have hs : closer G u v ⊂ univ := ⟨subset_univ _, fun he => hv (he (mem_univ _))⟩
  have hh := card_lt_card hs
  rw [card_univ, Fintype.card_fin] at hh
  exact_mod_cast And.intro hl hh

lemma ratio_bounds (hG : G.Connected) (hn : 2 < n) {u v : Fin n} (hne : u ≠ v) :
    0 ≤ ratio G u v ∧ ratio G u v ≤ 1 := by
  have h1 := closer_card G hG hne
  have h2 := closer_card G hG hne.symm
  have h3 (x : ℕ) (h : (x:ℝ) < n) : (x:ℝ)+1 ≤ n := by
    exact_mod_cast Nat.succ_le_of_lt (show x < n by exact_mod_cast h)
  have hd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  refine ⟨div_nonneg (abs_nonneg _) hd.le, ?_⟩
  rw [ratio, div_le_one hd, abs_le]
  constructor <;> linarith [h3 _ h1.2, h3 _ h2.2]

lemma score_antitone (hG : G.Connected) (hn : 2 < n) {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) :
    score G t ≤ score G p := by
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v hv
  have h := ratio_bounds G hG hn (ne_of_lt (mem_filter.mp hv).2)
  exact Real.rpow_le_rpow_of_exponent_ge' h.1 h.2 hp hpt

end StarThreshold
