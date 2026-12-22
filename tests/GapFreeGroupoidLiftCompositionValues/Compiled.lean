import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The free groupoid lift composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidLiftCompositionValues/article.tex --lean tests/GapFreeGroupoidLiftCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidLiftCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidLiftCompositionValues "article.tex" "fnv1a64:2d1faafb4250a0b8" with GapFreeGroupoidLiftCompositionValues.vocabulary
