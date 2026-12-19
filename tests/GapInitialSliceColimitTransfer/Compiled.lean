import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting the colimit property of a coslice diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialSliceColimitTransfer/article.tex --lean tests/GapInitialSliceColimitTransfer/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialSliceColimitTransfer.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialSliceColimitTransfer "article.tex" "fnv1a64:ac1af0c0202d4a9d" with GapInitialSliceColimitTransfer.vocabulary
