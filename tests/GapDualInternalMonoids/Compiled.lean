import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal comonoids and monoids in the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualInternalMonoids/article.tex --lean tests/GapDualInternalMonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualInternalMonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualInternalMonoids "article.tex" "fnv1a64:83e3e18cbc07fdb8" with GapDualInternalMonoids.vocabulary
