import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coordinate pullbacks on affine space.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSpaceCoordinates/article.tex --lean tests/GapAffineSpaceCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSpaceCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSpaceCoordinates "article.tex" "fnv1a64:96320f293193b2fd" with GapAffineSpaceCoordinates.vocabulary
