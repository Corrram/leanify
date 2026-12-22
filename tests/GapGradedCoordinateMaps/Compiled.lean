import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection onto homogeneous components.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedCoordinateMaps/article.tex --lean tests/GapGradedCoordinateMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedCoordinateMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedCoordinateMaps "article.tex" "fnv1a64:2368e14b84e09dce" with GapGradedCoordinateMaps.vocabulary
