import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting blocks from either end.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositionRecursiveCounts/article.tex --lean tests/GapCompositionRecursiveCounts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositionRecursiveCounts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositionRecursiveCounts "article.tex" "fnv1a64:f6f32f92142d607c" with GapCompositionRecursiveCounts.vocabulary
