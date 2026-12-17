import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Primitive Dirichlet characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA72/article.tex --lean tests/GapUnblockJA72/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA72.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapUnblockJA72 "article.tex" "fnv1a64:21c582aeb6766c1a" with GapUnblockJA72.vocabulary
