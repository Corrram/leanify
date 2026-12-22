import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators in integral algebra presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralRootModels/article.tex --lean tests/GapIntegralRootModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralRootModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralRootModels "article.tex" "fnv1a64:e56290e73824d299" with GapIntegralRootModels.vocabulary
