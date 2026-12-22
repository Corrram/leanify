import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elements of two-sided ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSidedIdealCarriers/article.tex --lean tests/GapTwoSidedIdealCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSidedIdealCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSidedIdealCarriers "article.tex" "fnv1a64:e264bb1acf5852dc" with GapTwoSidedIdealCarriers.vocabulary
