import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Addition on homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyParallelMaps/article.tex --lean tests/GapHomologyParallelMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyParallelMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyParallelMaps "article.tex" "fnv1a64:339ea2752a7b81ca" with GapHomologyParallelMaps.vocabulary
