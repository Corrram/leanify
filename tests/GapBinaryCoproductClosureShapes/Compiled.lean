import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary coproduct closure as a diagram closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCoproductClosureShapes/article.tex --lean tests/GapBinaryCoproductClosureShapes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCoproductClosureShapes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCoproductClosureShapes "article.tex" "fnv1a64:6a9917cec81f12d4" with GapBinaryCoproductClosureShapes.vocabulary
