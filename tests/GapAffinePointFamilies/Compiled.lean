import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine neighborhoods and families of points.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffinePointFamilies/article.tex --lean tests/GapAffinePointFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffinePointFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffinePointFamilies "article.tex" "fnv1a64:882b4d2c01e92776" with GapAffinePointFamilies.vocabulary
