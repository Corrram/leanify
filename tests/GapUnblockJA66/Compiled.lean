import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 4): Dirichlet characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA66/article.tex --lean tests/GapUnblockJA66/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA66.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA66 "article.tex" "fnv1a64:6933a0349bbb333b" with GapUnblockJA66.vocabulary
