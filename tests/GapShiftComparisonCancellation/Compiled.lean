import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of the comparison between a functor and a shift.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftComparisonCancellation/article.tex --lean tests/GapShiftComparisonCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftComparisonCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftComparisonCancellation "article.tex" "fnv1a64:80b442aef80bb681" with GapShiftComparisonCancellation.vocabulary
