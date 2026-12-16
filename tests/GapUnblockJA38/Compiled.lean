import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 3): Ideal classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA38/article.tex --lean tests/GapUnblockJA38/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA38.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA38 "article.tex" "fnv1a64:8a5dae00e21f5199" with GapUnblockJA38.vocabulary
