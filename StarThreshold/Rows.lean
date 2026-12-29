import StarThreshold.Geometry

open Finset SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The three disjoint classes charged to a non-root row. -/
def row (r v : Fin n) (p : ℝ) :=
  ((ratio G (parent G r v) v)^p +
    ∑ z ∈ children G r v, (ratio G (parent G r v) z)^p) +
    ∑ z ∈ distant G r v, (ratio G v z)^p

def PathsAtRoot (r : Fin n) : Prop :=
  (∀ z i, i ≤ G.dist r z → z ∈ below G r (atDepth G r z i) ∧ G.dist r (atDepth G r z i) = i) ∧
  (∀ v w z, z ∈ below G r v → z ∈ below G r w → G.dist r v = G.dist r w → v = w)

def Centred (r : Fin n) : Prop := ∀ v, v ≠ r → 2 * (below G r v).card ≤ n

end StarThreshold
