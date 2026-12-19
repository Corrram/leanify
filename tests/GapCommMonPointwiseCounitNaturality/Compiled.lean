import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit for the pointwise commutative monoid equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommMonPointwiseCounitNaturality/article.tex --lean tests/GapCommMonPointwiseCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommMonPointwiseCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommMonPointwiseCounitNaturality "article.tex" "fnv1a64:193142603f2bf353" with GapCommMonPointwiseCounitNaturality.vocabulary
