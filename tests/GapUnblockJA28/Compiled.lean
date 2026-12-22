import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 2): Formal sums and balls of archimedean classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA28/article.tex --lean tests/GapUnblockJA28/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA28.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA28 "article.tex" "fnv1a64:7c9c95e925c7a6ef" with GapUnblockJA28.vocabulary
