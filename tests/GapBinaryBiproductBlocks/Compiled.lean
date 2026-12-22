import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassembling a morphism from its four blocks.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiproductBlocks/article.tex --lean tests/GapBinaryBiproductBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiproductBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiproductBlocks "article.tex" "fnv1a64:2bab41cef43d1164" with GapBinaryBiproductBlocks.vocabulary
