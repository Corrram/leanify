import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite approximations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteTreeApproximationRoots/article.tex --lean tests/GapFiniteTreeApproximationRoots/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteTreeApproximationRoots.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteTreeApproximationRoots "article.tex" "fnv1a64:ed6f0fc9e32293f0" with GapFiniteTreeApproximationRoots.vocabulary
