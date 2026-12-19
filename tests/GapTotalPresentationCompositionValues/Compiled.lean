import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in the total category of a colimit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapTotalPresentationCompositionValues/article.tex --lean tests/GapTotalPresentationCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTotalPresentationCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTotalPresentationCompositionValues "article.tex" "fnv1a64:beb4c5e727878571" with GapTotalPresentationCompositionValues.vocabulary
