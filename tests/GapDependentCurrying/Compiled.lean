import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying a dependent function.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentCurrying/article.tex --lean tests/GapDependentCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentCurrying "article.tex" "fnv1a64:910d6fd77a9607c7" with GapDependentCurrying.vocabulary
