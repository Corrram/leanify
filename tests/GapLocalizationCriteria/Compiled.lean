import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial properties after localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationCriteria/article.tex --lean tests/GapLocalizationCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationCriteria "article.tex" "fnv1a64:c2bdc46f6b7da977" with GapLocalizationCriteria.vocabulary
