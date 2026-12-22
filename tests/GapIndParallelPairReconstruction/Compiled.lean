import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering parallel maps from a common filtered presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndParallelPairReconstruction/article.tex --lean tests/GapIndParallelPairReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndParallelPairReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndParallelPairReconstruction "article.tex" "fnv1a64:267169ee5b8565b3" with GapIndParallelPairReconstruction.vocabulary
