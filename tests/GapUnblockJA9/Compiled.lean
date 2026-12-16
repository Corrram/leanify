import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): The mixed space of a number field.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA9/article.tex --lean tests/GapUnblockJA9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA9 "article.tex" "fnv1a64:5c6a76291a92a62e" with GapUnblockJA9.vocabulary
