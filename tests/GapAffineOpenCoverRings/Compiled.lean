import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate rings of affine covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineOpenCoverRings/article.tex --lean tests/GapAffineOpenCoverRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineOpenCoverRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineOpenCoverRings "article.tex" "fnv1a64:dcfba4dc0fe983bd" with GapAffineOpenCoverRings.vocabulary
