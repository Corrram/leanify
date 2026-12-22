import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit for the pointwise comonoid equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonPointwiseCounitNaturality/article.tex --lean tests/GapComonPointwiseCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonPointwiseCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonPointwiseCounitNaturality "article.tex" "fnv1a64:edb5ebc7a5c85f1b" with GapComonPointwiseCounitNaturality.vocabulary
