import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 3): Classes of morphisms given by ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA34/article.tex --lean tests/GapUnblockJA34/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA34.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA34 "article.tex" "fnv1a64:23c074a03e9dd5fb" with GapUnblockJA34.vocabulary
