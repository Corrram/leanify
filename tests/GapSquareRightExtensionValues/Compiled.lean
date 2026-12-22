import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a right extension across a square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareRightExtensionValues/article.tex --lean tests/GapSquareRightExtensionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareRightExtensionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareRightExtensionValues "article.tex" "fnv1a64:6f1214e0e6dab991" with GapSquareRightExtensionValues.vocabulary
