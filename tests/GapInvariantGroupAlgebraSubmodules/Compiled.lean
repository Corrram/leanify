import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariant submodules and the group algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantGroupAlgebraSubmodules/article.tex --lean tests/GapInvariantGroupAlgebraSubmodules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantGroupAlgebraSubmodules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantGroupAlgebraSubmodules "article.tex" "fnv1a64:39a696b672ce67cf" with GapInvariantGroupAlgebraSubmodules.vocabulary
