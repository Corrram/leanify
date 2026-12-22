import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying a map between diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedFunctorCurrying/article.tex --lean tests/GapClosedFunctorCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedFunctorCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedFunctorCurrying "article.tex" "fnv1a64:3935e9436ee4f398" with GapClosedFunctorCurrying.vocabulary
