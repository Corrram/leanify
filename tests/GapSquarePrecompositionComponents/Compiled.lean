import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposing a commuting square twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquarePrecompositionComponents/article.tex --lean tests/GapSquarePrecompositionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquarePrecompositionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquarePrecompositionComponents "article.tex" "fnv1a64:9da5c4a3f63e36ca" with GapSquarePrecompositionComponents.vocabulary
