import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 2): Complex numbers as quaternions.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA30/article.tex --lean tests/GapUnblockJA30/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA30.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA30 "article.tex" "fnv1a64:2c114c70fb9f22e3" with GapUnblockJA30.vocabulary
