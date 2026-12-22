import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Swapping the variables of a diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSwappedFunctorLimits/article.tex --lean tests/GapSwappedFunctorLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSwappedFunctorLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSwappedFunctorLimits "article.tex" "fnv1a64:10f8eb1b3bc3f75b" with GapSwappedFunctorLimits.vocabulary
