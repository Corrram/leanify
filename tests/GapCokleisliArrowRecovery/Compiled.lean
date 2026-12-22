import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An arrow presented in the Cokleisli category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokleisliArrowRecovery/article.tex --lean tests/GapCokleisliArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokleisliArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokleisliArrowRecovery "article.tex" "fnv1a64:c5948b9b2544d2a6" with GapCokleisliArrowRecovery.vocabulary
