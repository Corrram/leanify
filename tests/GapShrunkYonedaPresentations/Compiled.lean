import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations by representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkYonedaPresentations/article.tex --lean tests/GapShrunkYonedaPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkYonedaPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkYonedaPresentations "article.tex" "fnv1a64:a69753006d5a56ad" with GapShrunkYonedaPresentations.vocabulary
