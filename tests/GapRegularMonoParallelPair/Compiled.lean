import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The parallel pair of a regular monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularMonoParallelPair/article.tex --lean tests/GapRegularMonoParallelPair/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularMonoParallelPair.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularMonoParallelPair "article.tex" "fnv1a64:06d6a70cbcef1754" with GapRegularMonoParallelPair.vocabulary
