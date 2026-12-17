import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kan extensions in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryExtensions/article.tex --lean tests/GapBicategoryExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryExtensions "article.tex" "fnv1a64:893f73c3f623d025" with GapBicategoryExtensions.vocabulary
