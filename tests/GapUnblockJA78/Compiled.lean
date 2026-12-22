import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Finite places and their prime ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA78/article.tex --lean tests/GapUnblockJA78/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA78.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA78 "article.tex" "fnv1a64:5379d5a4db8aba61" with GapUnblockJA78.vocabulary
