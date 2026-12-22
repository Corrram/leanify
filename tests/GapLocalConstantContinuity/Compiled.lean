import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuity into discrete spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalConstantContinuity/article.tex --lean tests/GapLocalConstantContinuity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalConstantContinuity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalConstantContinuity "article.tex" "fnv1a64:4c03231fb99e57e7" with GapLocalConstantContinuity.vocabulary
