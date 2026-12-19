import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Marked roots and root system bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedLieRootKernels/article.tex --lean tests/GapMarkedLieRootKernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedLieRootKernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedLieRootKernels "article.tex" "fnv1a64:e070b8bd48dbb399" with GapMarkedLieRootKernels.vocabulary
