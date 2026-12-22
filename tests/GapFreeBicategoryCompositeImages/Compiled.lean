import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a formal composite in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryCompositeImages/article.tex --lean tests/GapFreeBicategoryCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryCompositeImages "article.tex" "fnv1a64:7c7c1f072fadbd85" with GapFreeBicategoryCompositeImages.vocabulary
