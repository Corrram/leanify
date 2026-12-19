import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weights in the pushforward of cycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeCycleWeights/article.tex --lean tests/GapSchemeCycleWeights/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeCycleWeights.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeCycleWeights "article.tex" "fnv1a64:53a87e3f723ad6a6" with GapSchemeCycleWeights.vocabulary
