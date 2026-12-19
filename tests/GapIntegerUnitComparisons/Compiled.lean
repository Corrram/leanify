import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units in rings of integers with allowed poles.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerUnitComparisons/article.tex --lean tests/GapIntegerUnitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerUnitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerUnitComparisons "article.tex" "fnv1a64:5c7d60f6319dbfe8" with GapIntegerUnitComparisons.vocabulary
