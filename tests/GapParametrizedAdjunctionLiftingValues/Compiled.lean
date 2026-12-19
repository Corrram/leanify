import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting lifts through a parametrized adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapParametrizedAdjunctionLiftingValues/article.tex --lean tests/GapParametrizedAdjunctionLiftingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParametrizedAdjunctionLiftingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParametrizedAdjunctionLiftingValues "article.tex" "fnv1a64:e7a9a091785c869f" with GapParametrizedAdjunctionLiftingValues.vocabulary
