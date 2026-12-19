import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of refinement composites.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverRefinementComposites/article.tex --lean tests/GapHypercoverRefinementComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverRefinementComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverRefinementComposites "article.tex" "fnv1a64:b93e9acfd300ad66" with GapHypercoverRefinementComposites.vocabulary
