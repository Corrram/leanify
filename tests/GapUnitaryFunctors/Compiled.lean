import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strict unitarity and comparison maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitaryFunctors/article.tex --lean tests/GapUnitaryFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitaryFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitaryFunctors "article.tex" "fnv1a64:bdc6690622b65e51" with GapUnitaryFunctors.vocabulary
