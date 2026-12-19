import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of a restricted comma equality comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaRightEqValues/article.tex --lean tests/GapRestrictedCommaRightEqValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaRightEqValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaRightEqValues "article.tex" "fnv1a64:87ca90d72f5fed54" with GapRestrictedCommaRightEqValues.vocabulary
