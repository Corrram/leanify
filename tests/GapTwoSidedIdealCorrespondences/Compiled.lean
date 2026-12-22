import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two-sided ideals and congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSidedIdealCorrespondences/article.tex --lean tests/GapTwoSidedIdealCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSidedIdealCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSidedIdealCorrespondences "article.tex" "fnv1a64:ddcd784197022cc0" with GapTwoSidedIdealCorrespondences.vocabulary
