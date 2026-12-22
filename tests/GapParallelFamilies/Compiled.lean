import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cones over parallel families.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelFamilies/article.tex --lean tests/GapParallelFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelFamilies "article.tex" "fnv1a64:008a821ce2f01bca" with GapParallelFamilies.vocabulary
