import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kan lifts in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryLifts/article.tex --lean tests/GapBicategoryLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryLifts "article.tex" "fnv1a64:2f9297c98ab2a4c9" with GapBicategoryLifts.vocabulary
