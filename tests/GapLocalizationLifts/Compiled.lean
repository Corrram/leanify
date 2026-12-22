import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting algebra maps across localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationLifts/article.tex --lean tests/GapLocalizationLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationLifts "article.tex" "fnv1a64:0cb42100d9fe5bd2" with GapLocalizationLifts.vocabulary
