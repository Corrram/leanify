import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of shifted composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftedArrowFunctoriality/article.tex --lean tests/GapShiftedArrowFunctoriality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftedArrowFunctoriality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftedArrowFunctoriality "article.tex" "fnv1a64:22cbdd501288536c" with GapShiftedArrowFunctoriality.vocabulary
