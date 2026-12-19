import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Selection from iterated products.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentTupleComponents/article.tex --lean tests/GapDependentTupleComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentTupleComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentTupleComponents "article.tex" "fnv1a64:db9f70121665686c" with GapDependentTupleComponents.vocabulary
