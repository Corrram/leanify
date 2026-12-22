import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transfinite composition after weakening.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteCompositionWeakeningValues/article.tex --lean tests/GapTransfiniteCompositionWeakeningValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteCompositionWeakeningValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteCompositionWeakeningValues "article.tex" "fnv1a64:2d07d27ce8e17b57" with GapTransfiniteCompositionWeakeningValues.vocabulary
