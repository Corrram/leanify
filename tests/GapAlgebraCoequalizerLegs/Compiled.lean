import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map coequalizes the free pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCoequalizerLegs/article.tex --lean tests/GapAlgebraCoequalizerLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCoequalizerLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCoequalizerLegs "article.tex" "fnv1a64:07f1d9dea0ea1f4a" with GapAlgebraCoequalizerLegs.vocabulary
