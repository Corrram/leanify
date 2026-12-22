import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The continuant recurrence.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuantUpdates/article.tex --lean tests/GapContinuantUpdates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuantUpdates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuantUpdates "article.tex" "fnv1a64:c8512945450a7059" with GapContinuantUpdates.vocabulary
