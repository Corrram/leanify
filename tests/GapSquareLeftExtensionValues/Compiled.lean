import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a left extension across a square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareLeftExtensionValues/article.tex --lean tests/GapSquareLeftExtensionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareLeftExtensionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareLeftExtensionValues "article.tex" "fnv1a64:03d84cea5e8d6535" with GapSquareLeftExtensionValues.vocabulary
