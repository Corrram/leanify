import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of the pointwise and ordinary universal structures for right Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanUniversalAgreements/article.tex --lean tests/GapRightKanUniversalAgreements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanUniversalAgreements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanUniversalAgreements "article.tex" "fnv1a64:96f9af6a85e53124" with GapRightKanUniversalAgreements.vocabulary
