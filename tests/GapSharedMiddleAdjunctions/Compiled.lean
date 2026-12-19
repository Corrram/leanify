import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Overlapping adjoint triples.
Regenerate the pin with

    lake exe leanify prepare tests/GapSharedMiddleAdjunctions/article.tex --lean tests/GapSharedMiddleAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSharedMiddleAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSharedMiddleAdjunctions "article.tex" "fnv1a64:5289b909077b865d" with GapSharedMiddleAdjunctions.vocabulary
