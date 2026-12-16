import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Free products of additive groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA5/article.tex --lean tests/GapUnblockJA5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA5 "article.tex" "fnv1a64:9c7b39f60fd1ca76" with GapUnblockJA5.vocabulary
