import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under a chosen arrow factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapArChosenFactorizationValues/article.tex --lean tests/GapArChosenFactorizationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArChosenFactorizationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArChosenFactorizationValues "article.tex" "fnv1a64:e392563c0d8871ea" with GapArChosenFactorizationValues.vocabulary
