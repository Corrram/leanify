import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of the canonical reconstruction isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowReconstruction/article.tex --lean tests/GapCostructuredArrowReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowReconstruction "article.tex" "fnv1a64:1dc16b92f34c4edf" with GapCostructuredArrowReconstruction.vocabulary
