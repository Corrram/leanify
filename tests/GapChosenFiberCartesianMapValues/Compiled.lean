import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A chosen pullback map in a prefibered category.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenFiberCartesianMapValues/article.tex --lean tests/GapChosenFiberCartesianMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenFiberCartesianMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenFiberCartesianMapValues "article.tex" "fnv1a64:386120db40fa7046" with GapChosenFiberCartesianMapValues.vocabulary
