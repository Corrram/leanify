import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 3): Max-plus and min-plus semirings.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA40/article.tex --lean tests/GapUnblockJA40/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA40.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA40 "article.tex" "fnv1a64:af721f5789cf45bc" with GapUnblockJA40.vocabulary
