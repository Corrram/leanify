import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the path composition naturality comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathCompositionNaturalityValues/article.tex --lean tests/GapPathCompositionNaturalityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathCompositionNaturalityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathCompositionNaturalityValues "article.tex" "fnv1a64:0dffba8a62879996" with GapPathCompositionNaturalityValues.vocabulary
