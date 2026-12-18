import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite-measure covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanningCoverData/article.tex --lean tests/GapSpanningCoverData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanningCoverData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanningCoverData "article.tex" "fnv1a64:88a9164a141010e1" with GapSpanningCoverData.vocabulary
