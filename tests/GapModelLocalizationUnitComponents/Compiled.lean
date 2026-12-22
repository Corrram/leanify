import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancellation by the unit of a localization equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapModelLocalizationUnitComponents/article.tex --lean tests/GapModelLocalizationUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModelLocalizationUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModelLocalizationUnitComponents "article.tex" "fnv1a64:f7e78184cb96bd85" with GapModelLocalizationUnitComponents.vocabulary
