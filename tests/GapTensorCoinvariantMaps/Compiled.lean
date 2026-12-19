import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induction and tensor coinvariants.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorCoinvariantMaps/article.tex --lean tests/GapTensorCoinvariantMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorCoinvariantMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorCoinvariantMaps "article.tex" "fnv1a64:69b4ca73ccd23443" with GapTensorCoinvariantMaps.vocabulary
