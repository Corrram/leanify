import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of a shift with twisting.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwistedShiftComparisons/article.tex --lean tests/GapTwistedShiftComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwistedShiftComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwistedShiftComparisons "article.tex" "fnv1a64:70dbfc1cb995944c" with GapTwistedShiftComparisons.vocabulary
