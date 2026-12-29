import StarThreshold.Lower

/-!
A single nonsingleton branch below a centroid. Vertices of the branch have type `V`.
Depth starts at one, and `sub v` includes `v`. Only elementary rooted-tree facts
are needed. The root of the whole tree lies outside `V`.
-/

open Finset Real
noncomputable section
namespace StarThreshold

structure Branch (V : Type*) [Fintype V] where
  sub : V → Finset V
  depth : V → ℕ
  kids : V → Finset V
  atLeastTwo : 2 ≤ Fintype.card V
  depth_pos : ∀ v, 1 ≤ depth v
  self : ∀ v, v ∈ sub v
  nested : ∀ {v w}, w ∈ sub v → sub w ⊆ sub v
  deeper : ∀ {v w}, w ∈ sub v → w ≠ v → depth v < depth w
  comparable : ∀ {u v z}, z ∈ sub u → z ∈ sub v → u ∈ sub v ∨ v ∈ sub u
  above : ∀ v i, 1 ≤ i → i ≤ depth v → ∃ u, v ∈ sub u ∧ depth u = i
  child : ∀ {v w}, w ∈ kids v → w ∈ sub v
  child_ne : ∀ {v w}, w ∈ kids v → w ≠ v
  hasChild : ∀ v, 1 < (sub v).card → (kids v).Nonempty
  leafParent : ∀ w, (sub w).card = 1 → ∃ v, w ∈ kids v

namespace Branch
variable {V : Type*} [Fintype V] (T : Branch V)

def size (v : V) : ℝ := (T.sub v).card

def heavy (n p : ℝ) := univ.filter fun v => n / (8*p) < T.size v
def large (n p : ℝ) := univ.filter fun v => cutoff p*n/2 < T.size v

def far (v : V) := (T.sub v).filter fun z => T.depth v + 3 ≤ T.depth z

/-- The exact sum on all ancestor pairs at distances 1 and 2, via the midpoint rule. -/
def shortCost (n p : ℝ) := ∑ v : V, (((n-2*T.size v)/(n-2))^p +
    ∑ w ∈ T.kids v, ((n-T.size v-T.size w)/(n-2))^p)

/-- A lower bound using only long pairs within the branch. Both terms inside `max`
are lower bounds for imbalance. We use `n` rather than `n-2` in the denominator. -/
def weight (n p : ℝ) (v z : V) :=
  (max (n - 2*T.size v) ((T.depth v:ℝ) + T.depth z - 1) / n)^p

def longCost (n p : ℝ) := ∑ v : V, ∑ z ∈ T.far v, T.weight n p v z

theorem size_le (v : V) : T.size v ≤ (Fintype.card V : ℝ) := by
  unfold size
  exact_mod_cast (Finset.card_le_univ (T.sub v))

theorem size_mono {v z : V} (hz : z ∈ T.sub v) : T.size z ≤ T.size v := by
  unfold size
  exact_mod_cast (Finset.card_le_card (T.nested hz))

theorem depth_mono {v z : V} (hz : z ∈ T.sub v) : T.depth v ≤ T.depth z := by
  by_cases h : z = v
  · subst z; exact le_rfl
  exact (T.deeper hz h).le

theorem depth_inj {u v z : V} (hu : z ∈ T.sub u) (hv : z ∈ T.sub v)
    (he : T.depth u = T.depth v) : u = v := by
  by_contra h
  rcases T.comparable hu hv with h₁ | h₂
  · exact (T.deeper h₁ h).ne he.symm
  · exact (T.deeper h₂ (Ne.symm h)).ne he

theorem weight_nonneg {n : ℝ} (hn : 0 < n) (p : ℝ) (v z : V) : 0 ≤ T.weight n p v z := by
  have hp : (1:ℝ) ≤ T.depth v := by exact_mod_cast T.depth_pos v
  exact rpow_nonneg (div_nonneg (le_max_of_le_right (by linarith [Nat.cast_nonneg (α := ℝ) (T.depth z)])) hn.le) _

theorem long_nonneg {n : ℝ} (hn : 0 < n) (p : ℝ) : 0 ≤ T.longCost n p := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => T.weight_nonneg hn p _ _

end Branch
end StarThreshold
