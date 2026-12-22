import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionPostcompositionCellValues/article.tex --lean tests/GapLeftExtensionPostcompositionCellValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionPostcompositionCellValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionPostcompositionCellValues "article.tex" "fnv1a64:b58afbf1ac134932" with GapLeftExtensionPostcompositionCellValues.vocabulary
