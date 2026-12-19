import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the localization uniqueness comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationComparisonNaturality/article.tex --lean tests/GapLocalizationComparisonNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationComparisonNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationComparisonNaturality "article.tex" "fnv1a64:c9d8210d2338e9b7" with GapLocalizationComparisonNaturality.vocabulary
