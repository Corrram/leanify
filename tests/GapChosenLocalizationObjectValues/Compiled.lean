import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen localization on an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenLocalizationObjectValues/article.tex --lean tests/GapChosenLocalizationObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenLocalizationObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenLocalizationObjectValues "article.tex" "fnv1a64:8ab2ee46c6d139bd" with GapChosenLocalizationObjectValues.vocabulary
