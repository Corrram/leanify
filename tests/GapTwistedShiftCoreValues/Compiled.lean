import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A twist leaves each shift functor unchanged.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwistedShiftCoreValues/article.tex --lean tests/GapTwistedShiftCoreValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwistedShiftCoreValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwistedShiftCoreValues "article.tex" "fnv1a64:221b85f71cd105c0" with GapTwistedShiftCoreValues.vocabulary
