import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The interchange law for right adjoint squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightAdjointSquareInterchange/article.tex --lean tests/GapRightAdjointSquareInterchange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightAdjointSquareInterchange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightAdjointSquareInterchange "article.tex" "fnv1a64:573a7d0f462442c3" with GapRightAdjointSquareInterchange.vocabulary
