import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity morphism of a triangle.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangleComponentIdentities/article.tex --lean tests/GapTriangleComponentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangleComponentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangleComponentIdentities "article.tex" "fnv1a64:05e2ac335a74b571" with GapTriangleComponentIdentities.vocabulary
