import Leanify.Denote
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Trails

/-! # The meaning of the field `graphs`

A graph is a finite simple graph on `Fin n`, for some `n`; its vertex `i` is the number
`i + 1`, so that the vertices of a graph on `n` vertices are `1, …, n`. -/

namespace Leanify.Graphs
open SimpleGraph

/-- A finite simple graph with the vertices `1, …, n`. -/
def Graph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- The graph without vertices. -/
def Graph.empty : Graph := ⟨0, ⊥⟩

noncomputable section
open Classical

/-- `v` is a vertex of `G`: one of `1, …, n`. -/
def IsVertex (G : Graph) (v : ℝ) : Prop := ∃ i : Fin G.1, (i : ℝ) + 1 = v

def numVertices (G : Graph) : ℝ := G.1
def numEdges (G : Graph) : ℝ := Nat.card G.2.edgeSet

/-- The vertices `u` and `v` are adjacent in `G`. -/
def Adjacent (u v : ℝ) (G : Graph) : Prop := ∃ i j : Fin G.1, (i : ℝ) + 1 = u ∧ (j : ℝ) + 1 = v ∧ G.2.Adj i j

/-- The number of neighbours of `v` (`0` if `v` is not a vertex). -/
def degree (v : ℝ) (G : Graph) : ℝ := Nat.card {j : Fin G.1 // Adjacent v ((j : ℝ) + 1) G}

/-- The distance between the vertices `u` and `v` (`0` if they are not connected, or not
vertices). -/
def dist (u v : ℝ) (G : Graph) : ℝ :=
  if h : ∃ i j : Fin G.1, (i : ℝ) + 1 = u ∧ (j : ℝ) + 1 = v then G.2.dist h.choose h.choose_spec.choose else 0

/-- The vertices `u` and `v` are joined by a walk. -/
def Reachable (u v : ℝ) (G : Graph) : Prop :=
  ∃ i j : Fin G.1, (i : ℝ) + 1 = u ∧ (j : ℝ) + 1 = v ∧ G.2.Reachable i j

def minDegree (G : Graph) : ℝ := G.2.minDegree
def maxDegree (G : Graph) : ℝ := G.2.maxDegree
def chromaticNumber (G : Graph) : ℝ := G.2.chromaticNumber.toNat
def cliqueNumber (G : Graph) : ℝ := G.2.cliqueNum
def independenceNumber (G : Graph) : ℝ := G.2.indepNum
def numComponents (G : Graph) : ℝ := Nat.card G.2.ConnectedComponent
def diameter (G : Graph) : ℝ := G.2.diam
def girth (G : Graph) : ℝ := G.2.girth

def Connected (G : Graph) : Prop := G.2.Connected
def Acyclic (G : Graph) : Prop := G.2.IsAcyclic
def IsTree (G : Graph) : Prop := G.2.IsTree
def Bipartite (G : Graph) : Prop := G.2.Colorable 2
def Regular (G : Graph) : Prop := ∃ d, G.2.IsRegularOfDegree d
def Complete (G : Graph) : Prop := G.2 = ⊤
def Hamiltonian (G : Graph) : Prop := G.2.IsHamiltonian

def completeGraph (n : ℝ) : Graph := ⟨⌊n⌋₊, ⊤⟩
def cycleGraph (n : ℝ) : Graph := ⟨⌊n⌋₊, SimpleGraph.cycleGraph ⌊n⌋₊⟩
def pathGraph (n : ℝ) : Graph := ⟨⌊n⌋₊, SimpleGraph.pathGraph ⌊n⌋₊⟩
def emptyGraph (n : ℝ) : Graph := ⟨⌊n⌋₊, ⊥⟩

/-- `K_{m,n}`: the parts `{1, …, m}` and `{m+1, …, m+n}`. -/
def completeBipartite (m n : ℝ) : Graph :=
  ⟨⌊m⌋₊ + ⌊n⌋₊, SimpleGraph.fromRel fun i j => (i : ℕ) < ⌊m⌋₊ ∧ ⌊m⌋₊ ≤ (j : ℕ)⟩

def complement (G : Graph) : Graph := ⟨G.1, G.2ᶜ⟩

/-- `G` is `k`-colorable (Mathlib `SimpleGraph.Colorable`). -/
def Colorable (k : ℝ) (G : Graph) : Prop := ∃ m : ℕ, (m : ℝ) = k ∧ G.2.Colorable m
/-- A closed walk through every edge exactly once (Mathlib `SimpleGraph.Walk.IsEulerian`). -/
def Eulerian (G : Graph) : Prop := ∃ v : Fin G.1, ∃ w : G.2.Walk v v, w.IsEulerian
/-- A walk through every edge exactly once. -/
def EulerTrail (G : Graph) : Prop := ∃ u v : Fin G.1, ∃ w : G.2.Walk u v, w.IsEulerian
/-- A path through every vertex (Mathlib `SimpleGraph.Walk.IsHamiltonian`). -/
def HamiltonianPath (G : Graph) : Prop := ∃ u v : Fin G.1, ∃ w : G.2.Walk u v, w.IsHamiltonian
/-- A cycle of odd length. -/
def OddCycle (G : Graph) : Prop := ∃ v : Fin G.1, ∃ w : G.2.Walk v v, w.IsCycle ∧ Odd w.length
/-- The number of vertices of odd degree. -/
def numOddDegree (G : Graph) : ℝ := Nat.card {i : Fin G.1 // ∃ k : ℕ, degree ((i : ℝ) + 1) G = 2 * k + 1}
/-- The number of vertices of degree `k`. -/
def numOfDegree (k : ℝ) (G : Graph) : ℝ := Nat.card {i : Fin G.1 // degree ((i : ℝ) + 1) G = k}

/-- The sum of the degrees of the vertices (twice the number of edges, Mathlib
`SimpleGraph.sum_degrees_eq_twice_card_edges`). -/
def sumDegrees (G : Graph) : ℝ := ∑ i : Fin G.1, degree ((i : ℝ) + 1) G

/-- `H` is a spanning subgraph of `G`: the same vertices, and every edge of `H` is an edge of
`G` (Mathlib `SimpleGraph` `≤`). -/
def SpanningSub (G H : Graph) : Prop :=
  ∃ h : H.1 = G.1, ∀ i j : Fin H.1, H.2.Adj i j → G.2.Adj (Fin.cast h i) (Fin.cast h j)

/-- A vertex whose colour occurs once on the selected subgraph. -/
def HasCenter (G : Graph) {k : ℕ} (c : Fin G.1 → Fin k) (H : G.2.Subgraph) : Prop :=
  ∃ x ∈ H.verts, ∀ y ∈ H.verts, c y = c x → y = x

/-- Subgraphs traced by simple paths, including paths of length zero. -/
def PathSubgraph (G : Graph) (H : G.2.Subgraph) : Prop :=
  ∃ u v : Fin G.1, ∃ p : G.2.Walk u v, p.IsPath ∧ H = p.toSubgraph

theorem pathConnected (G : Graph) (H : G.2.Subgraph) (h : PathSubgraph G H) : H.Connected := by
  obtain ⟨_, _, p, _, rfl⟩ := h
  exact p.toSubgraph_connected

def CenteredOn (G : Graph) (family : G.2.Subgraph → Prop) (k : ℕ) : Prop :=
  ∃ c : Fin G.1 → Fin k, ∀ H, family H → HasCenter G c H

/-- Distinct colours witness existence even for the graph with no vertices. -/
theorem colorsExist (G : Graph) (family : G.2.Subgraph → Prop)
    (connected : ∀ H, family H → H.Connected) : ∃ k, CenteredOn G family k := by
  refine ⟨G.1, id, fun H h => ?_⟩
  obtain ⟨x, hx⟩ := (connected H h).nonempty
  exact ⟨x, hx, fun _ _ he => he⟩

def linearChromaticNumber (G : Graph) : ℝ :=
  Nat.find (colorsExist G (PathSubgraph G) (pathConnected G))

def centeredChromaticNumber (G : Graph) : ℝ :=
  Nat.find (colorsExist G (fun H => H.Connected) (fun _ h => h))

theorem linear_le_centered (G : Graph) :
    linearChromaticNumber G ≤ centeredChromaticNumber G := by
  unfold linearChromaticNumber centeredChromaticNumber
  apply Nat.cast_le.mpr
  apply Nat.find_min'
  obtain ⟨c, hc⟩ := Nat.find_spec (colorsExist G (fun H => H.Connected) (fun _ h => h))
  exact ⟨c, fun H h => hc H (pathConnected G H h)⟩

end

end Leanify.Graphs
