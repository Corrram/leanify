import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two presentations of an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionData/article.tex --lean tests/GapAdjunctionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionData "article.tex" "fnv1a64:34301b710eb605a0" with GapAdjunctionData.vocabulary
