import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibers specified by a unique index pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniquePairFibers/article.tex --lean tests/GapUniquePairFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniquePairFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniquePairFibers "article.tex" "fnv1a64:b1485d747da5557b" with GapUniquePairFibers.vocabulary
