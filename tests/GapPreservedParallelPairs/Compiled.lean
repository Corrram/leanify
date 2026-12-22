import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preserving parallel pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedParallelPairs/article.tex --lean tests/GapPreservedParallelPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedParallelPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedParallelPairs "article.tex" "fnv1a64:713b020bab66aec6" with GapPreservedParallelPairs.vocabulary
