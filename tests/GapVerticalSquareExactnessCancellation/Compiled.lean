import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancellation of Guitart exactness in vertical composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerticalSquareExactnessCancellation/article.tex --lean tests/GapVerticalSquareExactnessCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerticalSquareExactnessCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerticalSquareExactnessCancellation "article.tex" "fnv1a64:0d2cdb582ed6a642" with GapVerticalSquareExactnessCancellation.vocabulary
