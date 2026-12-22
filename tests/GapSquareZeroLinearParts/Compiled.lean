import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extracting the linear part.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareZeroLinearParts/article.tex --lean tests/GapSquareZeroLinearParts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareZeroLinearParts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareZeroLinearParts "article.tex" "fnv1a64:9deab8a4ceb2d812" with GapSquareZeroLinearParts.vocabulary
