import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An arrow presented in the Kleisli category.
Regenerate the pin with

    lake exe leanify prepare tests/GapKleisliArrowRecovery/article.tex --lean tests/GapKleisliArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKleisliArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKleisliArrowRecovery "article.tex" "fnv1a64:c05a3b371c3bb934" with GapKleisliArrowRecovery.vocabulary
