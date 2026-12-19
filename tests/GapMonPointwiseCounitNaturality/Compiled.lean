import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit for the pointwise monoid equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonPointwiseCounitNaturality/article.tex --lean tests/GapMonPointwiseCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonPointwiseCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonPointwiseCounitNaturality "article.tex" "fnv1a64:bb15c3ee69c94299" with GapMonPointwiseCounitNaturality.vocabulary
