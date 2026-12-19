import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sieves and presieves in slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceSieves/article.tex --lean tests/GapSliceSieves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceSieves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceSieves "article.tex" "fnv1a64:82ceee52e8bfd882" with GapSliceSieves.vocabulary
