import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise operations on finite words.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordOperations/article.tex --lean tests/GapWordOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordOperations "article.tex" "fnv1a64:e06a3205e755b952" with GapWordOperations.vocabulary
