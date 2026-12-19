import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition on path categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathFunctorComposition/article.tex --lean tests/GapPathFunctorComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathFunctorComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathFunctorComposition "article.tex" "fnv1a64:d23fb39b3b656ca4" with GapPathFunctorComposition.vocabulary
