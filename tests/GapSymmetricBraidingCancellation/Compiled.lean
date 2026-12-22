import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two successive swaps of tensor factors cancel.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricBraidingCancellation/article.tex --lean tests/GapSymmetricBraidingCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricBraidingCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricBraidingCancellation "article.tex" "fnv1a64:59fdefca862d7a18" with GapSymmetricBraidingCancellation.vocabulary
