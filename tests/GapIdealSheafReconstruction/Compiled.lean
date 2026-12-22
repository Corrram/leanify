import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing an ideal sheaf by coinsertion.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealSheafReconstruction/article.tex --lean tests/GapIdealSheafReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealSheafReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealSheafReconstruction "article.tex" "fnv1a64:8535ffe7465fa7dd" with GapIdealSheafReconstruction.vocabulary
