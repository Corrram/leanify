import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting underlying isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalAlgebraIsoLifts/article.tex --lean tests/GapInternalAlgebraIsoLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalAlgebraIsoLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalAlgebraIsoLifts "article.tex" "fnv1a64:c52cbcc5ef5bf53a" with GapInternalAlgebraIsoLifts.vocabulary
