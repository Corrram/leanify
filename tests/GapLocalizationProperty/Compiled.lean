import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The strict universal property of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationProperty/article.tex --lean tests/GapLocalizationProperty/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationProperty.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationProperty "article.tex" "fnv1a64:db801781a990f73a" with GapLocalizationProperty.vocabulary
