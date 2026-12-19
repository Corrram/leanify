import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels of periodic projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclicProjections/article.tex --lean tests/GapCyclicProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclicProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclicProjections "article.tex" "fnv1a64:725b4968a9038f20" with GapCyclicProjections.vocabulary
