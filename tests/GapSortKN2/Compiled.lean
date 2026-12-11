import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-09) said through sorts built from a type of the article: unordered pairs (Mathlib `Sym2`) with their elements, diagonal, image under a map, the pairs of a symmetric relation, the symmetric square of a set, list and multiset, the polar form of a map, and the edges of a simple graph (edge set, deleting edges, incidence set, the graph of a set of pairs, bridges); a type with a top or a bottom adjoined (`WithTop`, `WithBot`) with its order, the finite value of an element, the image under a map, and the least and greatest element of a finite set and of a list.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortKN2/article.tex --lean tests/GapSortKN2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortKN2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortKN2 "article.tex" "fnv1a64:582c6e1eb758bcab" with GapSortKN2.vocabulary
