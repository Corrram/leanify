import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square for converting a right fraction to a left fraction.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightFractionConversionValues/article.tex --lean tests/GapRightFractionConversionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightFractionConversionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightFractionConversionValues "article.tex" "fnv1a64:05d192817162603a" with GapRightFractionConversionValues.vocabulary
