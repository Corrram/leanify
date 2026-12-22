import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of the extension of a slice diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalSliceCompositionValues/article.tex --lean tests/GapTerminalSliceCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalSliceCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalSliceCompositionValues "article.tex" "fnv1a64:c9c4d33875913441" with GapTerminalSliceCompositionValues.vocabulary
