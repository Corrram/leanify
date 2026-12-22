import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison and transition maps for localized modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationComparison/article.tex --lean tests/GapLocalizationComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationComparison "article.tex" "fnv1a64:2cb278689d2c11f2" with GapLocalizationComparison.vocabulary
