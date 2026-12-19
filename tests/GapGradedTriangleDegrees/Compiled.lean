import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degree arithmetic in the triangle identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTriangleDegrees/article.tex --lean tests/GapGradedTriangleDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTriangleDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTriangleDegrees "article.tex" "fnv1a64:c300a3717defde84" with GapGradedTriangleDegrees.vocabulary
