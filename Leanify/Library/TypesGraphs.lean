import Leanify.Library.TypesTableFirst

/-! # Vocabulary: the vertices and the edges of a graph

The words of `types` for what every text about graphs speaks of: a *vertex* and an *edge* of a simple
graph, of a walk and of a set of edges, and an edge *incident with* a vertex. They use the constants of
`types` (`Leanify.Library.TypesTableFirst`) and add none: an edge is an unordered pair of vertices
(Mathlib `Sym2 V`), and `v\in e` says that `v` is one of its two members.

    Let $V$ be a finite set, let $G$ be a simple graph on $V$ and let $e$ be an edge of $G$.
    Then there is a vertex $v$ of $G$ incident with $e$.

`Leanify.Library.Fields` puts these entries after those of `Types.vocab`. -/

namespace Leanify.Types
open Build Core

namespace SegA

/-- The unordered pairs of elements of the type, such as the edges of a graph on it (Mathlib `Sym2 V`). -/
abbrev EDGE : Ty := cls (K0 + 153)
/-- The walks in the simple graphs on the type. -/
abbrev WALK : Ty := .tapp (.tcon (K0 + 480)) P

/-- `v ∈ e` for a vertex and an edge. -/
private def endOf (e v : B) : B := k2 (C0 + 1985) e v

/-- A noun of vertices or of edges (`t`) that takes a complement of type `s`. -/
private def graphNoun (sing plural : Phrase) (t s : Ty) (preps : List Codes) (rel : B → B → B) (doc : String) : Noun :=
  { sing := sing, plural := plural, ty := t, pred := close (lamT t (fun _ => tt) fun _ => tt), needsArg := true,
    arg := some (preps, s, close <| lamT s (fun _ => tt) fun a => lamT t (fun _ => tt) fun x => rel a x), doc := doc }

/-- `incident with $v$` and `incident to $v$` of an object of type `t`, about one of type `s`. -/
private def incidence (t s : Ty) (rel : B → B → B) (doc : String) : List Modifier :=
  [phrase!"incident with $v$", phrase!"incident to $v$"].map fun p =>
    { phrase := p, prenominal := false, ty := t,
      pred := close <| lamT s (fun _ => tt) fun a => lamT t (fun _ => tt) fun x => rel a x, doc := doc }

/-- The entries of this module, for every type. -/
def graphWords : Generic where
  nouns := [
    graphNoun phrase!"vertex" phrase!"vertices" P GR [w!"of", w!"in"] (fun _ _ => tt)
      "of a simple graph on `V`: an element of `V`: `Let $v$ be a vertex of $G$`",
    graphNoun phrase!"vertex" phrase!"vertices" P WALK [w!"of", w!"on"] (k2 (C0 + 6378))
      "of a walk in a simple graph: a vertex that it visits (Mathlib `v ∈ p.support`)",
    graphNoun phrase!"edge" phrase!"edges" EDGE GR [w!"of", w!"in"] (k2 (C0 + 2003))
      "of a simple graph: an unordered pair of adjacent vertices: `Let $e$ be an edge of $G$` (Mathlib `e ∈ G.edgeSet`)",
    graphNoun phrase!"edge" phrase!"edges" EDGE WALK [w!"of", w!"on"] (k2 (C0 + 6380))
      "of a walk in a simple graph: an edge that it uses (Mathlib `e ∈ p.edges`)",
    graphNoun phrase!"edge" phrase!"edges" EDGE (EDGE ⟶ .prop) [w!"of", w!"in"] (fun s e => app s e)
      "of a set `F` of edges: an element of `F`: `every edge $e$ of $F$`",
    graphNoun phrase!"end" phrase!"ends" P EDGE [w!"of"] endOf
      "of an edge: one of its two vertices (Mathlib `v ∈ e`)",
    graphNoun phrase!"endpoint" phrase!"endpoints" P EDGE [w!"of"] endOf
      "of an edge: one of its two vertices (Mathlib `v ∈ e`)"]
  -- (the neighbours of a vertex, in the spelling and with the words of most articles; the closed neighborhood has the vertex too)
  notions :=
    let N (v g : B) : B := k2 230 g v
    let entry (name : Phrase) (value : Tm) (doc : String) : Notion := { name := name, ty := P ⟶ GR ⟶ SP, value := value, doc := doc }
    let opened := close <| lamT P (fun _ => tt) fun v => lamT GR (fun _ => tt) fun g => N v g
    let closed := close <| lamT P (fun _ => tt) fun v => lamT GR (fun _ => tt) fun g => lamT P (fun _ => tt) fun w => or (eq w v) (app (N v g) w)
    ([phrase!"neighborhood of $v$ in $v$", phrase!"neighbourhood of $v$ in $v$", phrase!"set of neighbors of $v$ in $v$", phrase!"neighbor set of $v$ in $v$",
      phrase!"open neighborhood of $v$ in $v$", phrase!"open neighbourhood of $v$ in $v$"].map
        fun p => entry p opened "of a vertex of a simple graph: the vertices adjacent to it (Mathlib `G.neighborSet v`)") ++
    ([phrase!"closed neighborhood of $v$ in $v$", phrase!"closed neighbourhood of $v$ in $v$"].map
        fun p => entry p closed "of a vertex of a simple graph: the vertex and the vertices adjacent to it")
  mods :=
    incidence EDGE P (fun v e => endOf e v)
      "of an edge and a vertex: the vertex is one of the two ends of the edge: `an edge $e\\in F$ incident with $v$` (Mathlib `v ∈ e`)" ++
    incidence P EDGE endOf
      "of a vertex and an edge: the vertex is one of the two ends of the edge (Mathlib `v ∈ e`)"

end SegA
end Leanify.Types
