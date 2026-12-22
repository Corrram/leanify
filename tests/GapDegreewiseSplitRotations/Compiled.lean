import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degreewise split triangles and rotations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDegreewiseSplitRotations/article.tex --lean tests/GapDegreewiseSplitRotations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDegreewiseSplitRotations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDegreewiseSplitRotations "article.tex" "fnv1a64:c7992b50fb0acd37" with GapDegreewiseSplitRotations.vocabulary
