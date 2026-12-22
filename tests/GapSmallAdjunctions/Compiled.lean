import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality of adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallAdjunctions/article.tex --lean tests/GapSmallAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallAdjunctions "article.tex" "fnv1a64:3a0bd709def30e54" with GapSmallAdjunctions.vocabulary
