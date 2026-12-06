import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ordered and topological algebraic structures, convex sets, balls and bounded sets of a metric space, subgroups, group actions and affine spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebra/article.tex --lean tests/GapAlgebra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebra "article.tex" "fnv1a64:67d9c3b09d5bf175" with GapAlgebra.vocabulary
