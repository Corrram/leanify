import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Density along two successive equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseEquivalencePostcompositionValues/article.tex --lean tests/GapDenseEquivalencePostcompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseEquivalencePostcompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseEquivalencePostcompositionValues "article.tex" "fnv1a64:032ce93b613df682" with GapDenseEquivalencePostcompositionValues.vocabulary
