import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives of group boundaries.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundaryLifts/article.tex --lean tests/GapBoundaryLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundaryLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundaryLifts "article.tex" "fnv1a64:f4bec5907a6395b9" with GapBoundaryLifts.vocabulary
