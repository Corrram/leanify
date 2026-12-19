import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a strongly cartesian morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongCartesianFactors/article.tex --lean tests/GapStrongCartesianFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongCartesianFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongCartesianFactors "article.tex" "fnv1a64:e453fc6e9055be60" with GapStrongCartesianFactors.vocabulary
