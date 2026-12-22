import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Incidence kernels.
Regenerate the pin with

    lake exe leanify prepare tests/GapIncidenceKernelEntries/article.tex --lean tests/GapIncidenceKernelEntries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIncidenceKernelEntries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIncidenceKernelEntries "article.tex" "fnv1a64:3ecc12eb8008de78" with GapIncidenceKernelEntries.vocabulary
