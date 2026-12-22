import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cokernels in the snake diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSnakeColumnCokernelMaps/article.tex --lean tests/GapSnakeColumnCokernelMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSnakeColumnCokernelMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSnakeColumnCokernelMaps "article.tex" "fnv1a64:b7ef9bafd19f814c" with GapSnakeColumnCokernelMaps.vocabulary
