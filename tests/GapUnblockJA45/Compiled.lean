import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 3): Saturations and preorderings.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA45/article.tex --lean tests/GapUnblockJA45/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA45.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA45 "article.tex" "fnv1a64:f416ceaad298f3e5" with GapUnblockJA45.vocabulary
