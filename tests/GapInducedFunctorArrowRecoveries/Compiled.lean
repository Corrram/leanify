import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of an arrow in an induced category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedFunctorArrowRecoveries/article.tex --lean tests/GapInducedFunctorArrowRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedFunctorArrowRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedFunctorArrowRecoveries "article.tex" "fnv1a64:b74325865ec55e1a" with GapInducedFunctorArrowRecoveries.vocabulary
