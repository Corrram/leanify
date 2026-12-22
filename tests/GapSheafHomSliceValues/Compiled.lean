import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The value of the morphism sheaf on an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafHomSliceValues/article.tex --lean tests/GapSheafHomSliceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafHomSliceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafHomSliceValues "article.tex" "fnv1a64:96d8cdd062c69a0b" with GapSheafHomSliceValues.vocabulary
