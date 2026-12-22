import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of type-valued diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionLimitComparisons/article.tex --lean tests/GapSectionLimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionLimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionLimitComparisons "article.tex" "fnv1a64:40ee9546cbceb22e" with GapSectionLimitComparisons.vocabulary
