import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Frobenius and perfect closures.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedFrobenius/article.tex --lean tests/GapBoundedFrobenius/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedFrobenius.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedFrobenius "article.tex" "fnv1a64:a5ba13a72819a7ab" with GapBoundedFrobenius.vocabulary
