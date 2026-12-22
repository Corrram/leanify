import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The numerator of a negative left fraction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionNegativeValues/article.tex --lean tests/GapLeftFractionNegativeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionNegativeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionNegativeValues "article.tex" "fnv1a64:0db5df5097a76d2a" with GapLeftFractionNegativeValues.vocabulary
