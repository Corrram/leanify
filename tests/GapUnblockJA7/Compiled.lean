import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Infinite places and complex embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA7/article.tex --lean tests/GapUnblockJA7/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA7.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA7 "article.tex" "fnv1a64:f1b650b91d3cabed" with GapUnblockJA7.vocabulary
