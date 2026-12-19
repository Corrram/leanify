import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The negative of a localized left fraction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationNegativeFractionValues/article.tex --lean tests/GapLocalizationNegativeFractionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationNegativeFractionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationNegativeFractionValues "article.tex" "fnv1a64:5e2932ec9fd1a1da" with GapLocalizationNegativeFractionValues.vocabulary
