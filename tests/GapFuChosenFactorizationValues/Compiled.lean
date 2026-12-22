import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under a chosen functorial factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFuChosenFactorizationValues/article.tex --lean tests/GapFuChosenFactorizationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFuChosenFactorizationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFuChosenFactorizationValues "article.tex" "fnv1a64:3805d54cbc9cf2f0" with GapFuChosenFactorizationValues.vocabulary
