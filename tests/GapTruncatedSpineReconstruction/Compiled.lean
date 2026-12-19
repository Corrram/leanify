import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of a family of paths from their representing simplices.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncatedSpineReconstruction/article.tex --lean tests/GapTruncatedSpineReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncatedSpineReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncatedSpineReconstruction "article.tex" "fnv1a64:09285312ccab18b5" with GapTruncatedSpineReconstruction.vocabulary
