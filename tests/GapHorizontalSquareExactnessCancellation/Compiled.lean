import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancellation of Guitart exactness in horizontal composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalSquareExactnessCancellation/article.tex --lean tests/GapHorizontalSquareExactnessCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalSquareExactnessCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalSquareExactnessCancellation "article.tex" "fnv1a64:401f7d111039f654" with GapHorizontalSquareExactnessCancellation.vocabulary
