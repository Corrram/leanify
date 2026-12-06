import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): cospherical and concyclic sets, points between points, the affine segment and the inversion in a sphere, tangent cones, conformal maps, maps of temperate growth and d-smooth maps of diffeological spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeometry3/article.tex --lean tests/GapGeometry3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeometry3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeometry3 "article.tex" "fnv1a64:c049ae6f43583f00" with GapGeometry3.vocabulary
