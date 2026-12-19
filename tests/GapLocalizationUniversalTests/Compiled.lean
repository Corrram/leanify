import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization and representative induction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationUniversalTests/article.tex --lean tests/GapLocalizationUniversalTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationUniversalTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationUniversalTests "article.tex" "fnv1a64:4d46835b73d583bb" with GapLocalizationUniversalTests.vocabulary
