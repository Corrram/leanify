import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback over presheaves of commutative rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativePresheafTransfers/article.tex --lean tests/GapCommutativePresheafTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativePresheafTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativePresheafTransfers "article.tex" "fnv1a64:d6b35956834d022c" with GapCommutativePresheafTransfers.vocabulary
