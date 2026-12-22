import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on coinvariants and their kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledCoinvariantActions/article.tex --lean tests/GapBundledCoinvariantActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledCoinvariantActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledCoinvariantActions "article.tex" "fnv1a64:8280d6b08b67fcba" with GapBundledCoinvariantActions.vocabulary
