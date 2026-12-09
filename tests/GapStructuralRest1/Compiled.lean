import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structural leftovers: products of finite index sets as finite index sets, matrices indexed by them (Kronecker products, vectorization, diagonal blocks), the complete equipartite graph, oriented modules, pushout squares of commutative rings, relations of normed spaces and algebras, quadratic maps, cardinal-generated filters, sets of choosing maps of a family (cylinders, dependence on coordinates), the pairing of choosing maps, maps continuous along a family of spaces, spaces of bundled maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuralRest1/article.tex --lean tests/GapStructuralRest1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuralRest1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuralRest1 "article.tex" "fnv1a64:b36c23ec91eee93d" with GapStructuralRest1.vocabulary
