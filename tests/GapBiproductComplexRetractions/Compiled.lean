import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splitting the biproduct sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductComplexRetractions/article.tex --lean tests/GapBiproductComplexRetractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductComplexRetractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductComplexRetractions "article.tex" "fnv1a64:9d8af6566728cbad" with GapBiproductComplexRetractions.vocabulary
