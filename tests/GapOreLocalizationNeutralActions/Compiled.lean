import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Neutral actions in Ore localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreLocalizationNeutralActions/article.tex --lean tests/GapOreLocalizationNeutralActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreLocalizationNeutralActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreLocalizationNeutralActions "article.tex" "fnv1a64:17b1d6080db387ba" with GapOreLocalizationNeutralActions.vocabulary
