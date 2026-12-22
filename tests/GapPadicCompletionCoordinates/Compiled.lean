import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): p-adic numbers in local coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapPadicCompletionCoordinates/article.tex --lean tests/GapPadicCompletionCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPadicCompletionCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPadicCompletionCoordinates "article.tex" "fnv1a64:530ee84882da4b1d" with GapPadicCompletionCoordinates.vocabulary
