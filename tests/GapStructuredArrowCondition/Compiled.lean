import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced property of structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowCondition/article.tex --lean tests/GapStructuredArrowCondition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowCondition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowCondition "article.tex" "fnv1a64:bbba1c3eb2e3a860" with GapStructuredArrowCondition.vocabulary
