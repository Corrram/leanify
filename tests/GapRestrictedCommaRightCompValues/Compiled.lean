import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of a restricted comma composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaRightCompValues/article.tex --lean tests/GapRestrictedCommaRightCompValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaRightCompValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaRightCompValues "article.tex" "fnv1a64:999ed6f8d7a28d2a" with GapRestrictedCommaRightCompValues.vocabulary
