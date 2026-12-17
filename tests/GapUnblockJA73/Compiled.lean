import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): The completed L-function of a Dirichlet character.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA73/article.tex --lean tests/GapUnblockJA73/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA73.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA73 "article.tex" "fnv1a64:9c31d0ca28048d21" with GapUnblockJA73.vocabulary
