import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit of a total left derived functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapTotalLeftDerivedCounitNaturality/article.tex --lean tests/GapTotalLeftDerivedCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTotalLeftDerivedCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTotalLeftDerivedCounitNaturality "article.tex" "fnv1a64:0628cbf3fc5a93bb" with GapTotalLeftDerivedCounitNaturality.vocabulary
