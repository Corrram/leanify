import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Specifying an action in the centroid.
Regenerate the pin with

    lake exe leanify prepare tests/GapCentroidScalarFormulas/article.tex --lean tests/GapCentroidScalarFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCentroidScalarFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCentroidScalarFormulas "article.tex" "fnv1a64:5e872e63be02f0a8" with GapCentroidScalarFormulas.vocabulary
