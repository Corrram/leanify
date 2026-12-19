import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an inverse.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareZeroInvertibility/article.tex --lean tests/GapSquareZeroInvertibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareZeroInvertibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareZeroInvertibility "article.tex" "fnv1a64:b634f0be0e19b59e" with GapSquareZeroInvertibility.vocabulary
