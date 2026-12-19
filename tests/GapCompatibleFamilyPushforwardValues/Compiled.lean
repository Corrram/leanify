import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an element of a compatible family after pushforward.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleFamilyPushforwardValues/article.tex --lean tests/GapCompatibleFamilyPushforwardValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleFamilyPushforwardValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleFamilyPushforwardValues "article.tex" "fnv1a64:171943c124a86418" with GapCompatibleFamilyPushforwardValues.vocabulary
