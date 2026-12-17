import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Modular forms of level one.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA82/article.tex --lean tests/GapUnblockJA82/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA82.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA82 "article.tex" "fnv1a64:31f237e3e280db9a" with GapUnblockJA82.vocabulary
