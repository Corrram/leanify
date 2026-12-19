import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition at each vertex of a square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareCompositionComponents/article.tex --lean tests/GapSquareCompositionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareCompositionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareCompositionComponents "article.tex" "fnv1a64:185c67caf94458c5" with GapSquareCompositionComponents.vocabulary
