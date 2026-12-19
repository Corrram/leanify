import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image comparison for the opposite of an abelian category.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianOppositeImageFactors/article.tex --lean tests/GapAbelianOppositeImageFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianOppositeImageFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianOppositeImageFactors "article.tex" "fnv1a64:0d9c9b6d3db95347" with GapAbelianOppositeImageFactors.vocabulary
