import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Gluing over a prehypercover.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongHypercoverGluing/article.tex --lean tests/GapStrongHypercoverGluing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongHypercoverGluing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongHypercoverGluing "article.tex" "fnv1a64:f26f48605d7cec34" with GapStrongHypercoverGluing.vocabulary
