import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension and localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationBaseChanges/article.tex --lean tests/GapLocalizationBaseChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationBaseChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationBaseChanges "article.tex" "fnv1a64:d52a2abe1d0e9ea9" with GapLocalizationBaseChanges.vocabulary
