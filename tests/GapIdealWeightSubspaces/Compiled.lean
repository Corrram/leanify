import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weight spaces of Lie ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealWeightSubspaces/article.tex --lean tests/GapIdealWeightSubspaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealWeightSubspaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealWeightSubspaces "article.tex" "fnv1a64:7a8c84e2fc9e537c" with GapIdealWeightSubspaces.vocabulary
