import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of right extension counits.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionCounitSquares/article.tex --lean tests/GapRightExtensionCounitSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionCounitSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionCounitSquares "article.tex" "fnv1a64:205f630a34a47343" with GapRightExtensionCounitSquares.vocabulary
