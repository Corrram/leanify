import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of pushout in restricted coslice categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedPushoutCompositionValues/article.tex --lean tests/GapRestrictedPushoutCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedPushoutCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedPushoutCompositionValues "article.tex" "fnv1a64:38a71accbae17e97" with GapRestrictedPushoutCompositionValues.vocabulary
