import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cotangent spaces of composite presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedCotangentBoundaries/article.tex --lean tests/GapPresentedCotangentBoundaries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedCotangentBoundaries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedCotangentBoundaries "article.tex" "fnv1a64:5b40e2b3be995a82" with GapPresentedCotangentBoundaries.vocabulary
