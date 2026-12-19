import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced comparison of presheaf extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafKanSquares/article.tex --lean tests/GapPresheafKanSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafKanSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafKanSquares "article.tex" "fnv1a64:e470b4c1730ef183" with GapPresheafKanSquares.vocabulary
