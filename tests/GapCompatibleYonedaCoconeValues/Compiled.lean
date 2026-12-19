import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the cocone of a compatible Yoneda family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleYonedaCoconeValues/article.tex --lean tests/GapCompatibleYonedaCoconeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleYonedaCoconeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleYonedaCoconeValues "article.tex" "fnv1a64:f72e92fc0694786c" with GapCompatibleYonedaCoconeValues.vocabulary
