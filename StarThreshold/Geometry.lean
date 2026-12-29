import StarThreshold.Index

/-! Vertex conventions for rooted trees and balanced double brooms. -/
open Finset SimpleGraph
noncomputable section
namespace StarThreshold
variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Root `r`, subtree rooted at `v`, including `v`. -/
def below (r v : Fin n) := univ.filter fun z => G.dist r v + G.dist v z = G.dist r z

/-- Vertex at level `i` on the path from `r` to `z` when it exists. -/
def atDepth (r z : Fin n) (i : ℕ) := by
  classical
  exact if h : ∃ v, z ∈ below G r v ∧ G.dist r v = i then h.choose else r

def children (r v : Fin n) := (below G r v).filter fun z => G.dist r z = G.dist r v + 1
def distant (r v : Fin n) := (below G r v).filter fun z => G.dist r v + 3 ≤ G.dist r z

def parent (r v : Fin n) := atDepth G r v (G.dist r v - 1)

/-- Vertices 0 through k-1 form the path. The next a leaves are on the left. -/
def position (k a i : ℕ) := if i < k then i+1 else if i < k+a then 0 else k+1

def BroomMetric (k a : ℕ) : Prop := ∀ u v : Fin n, G.dist u v =
  if u = v then 0 else if position k a u.val = position k a v.val then 2
  else (position k a u.val - position k a v.val) + (position k a v.val - position k a u.val)

end StarThreshold
