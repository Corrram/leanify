import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of functors between structured arrow categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredFunctorComposition/article.tex --lean tests/GapStructuredFunctorComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredFunctorComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredFunctorComposition "article.tex" "fnv1a64:13b0bb7f448a4929" with GapStructuredFunctorComposition.vocabulary
