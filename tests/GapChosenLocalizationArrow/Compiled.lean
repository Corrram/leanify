import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image of an arrow in a chosen localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenLocalizationArrow/article.tex --lean tests/GapChosenLocalizationArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenLocalizationArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenLocalizationArrow "article.tex" "fnv1a64:b10d0326651143b2" with GapChosenLocalizationArrow.vocabulary
