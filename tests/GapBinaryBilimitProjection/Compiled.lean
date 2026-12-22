import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of the canonical map into a binary biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBilimitProjection/article.tex --lean tests/GapBinaryBilimitProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBilimitProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBilimitProjection "article.tex" "fnv1a64:0b10b8c8a77ef33f" with GapBinaryBilimitProjection.vocabulary
