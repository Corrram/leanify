import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free groups as coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeProductsOfCyclicGroups/article.tex --lean tests/GapFreeProductsOfCyclicGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeProductsOfCyclicGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeProductsOfCyclicGroups "article.tex" "fnv1a64:7f8a5ef81f83a4d6" with GapFreeProductsOfCyclicGroups.vocabulary
