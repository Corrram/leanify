import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels in the snake diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSnakeColumnKernelMaps/article.tex --lean tests/GapSnakeColumnKernelMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSnakeColumnKernelMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSnakeColumnKernelMaps "article.tex" "fnv1a64:0bf459bf6d00980f" with GapSnakeColumnKernelMaps.vocabulary
