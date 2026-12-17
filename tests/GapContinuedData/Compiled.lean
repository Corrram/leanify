import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simple and regular continued fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuedData/article.tex --lean tests/GapContinuedData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuedData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuedData "article.tex" "fnv1a64:0f11669ff306cc4e" with GapContinuedData.vocabulary
