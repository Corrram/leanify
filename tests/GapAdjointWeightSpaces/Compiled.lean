import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjoint weight spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointWeightSpaces/article.tex --lean tests/GapAdjointWeightSpaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointWeightSpaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointWeightSpaces "article.tex" "fnv1a64:d8cfbff1684816bc" with GapAdjointWeightSpaces.vocabulary
