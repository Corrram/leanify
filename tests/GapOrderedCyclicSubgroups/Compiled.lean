import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered cyclic subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedCyclicSubgroups/article.tex --lean tests/GapOrderedCyclicSubgroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedCyclicSubgroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedCyclicSubgroups "article.tex" "fnv1a64:9fe93b011ff232ff" with GapOrderedCyclicSubgroups.vocabulary
