import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Homogeneous hulls and classes of ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA79/article.tex --lean tests/GapUnblockJA79/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA79.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA79 "article.tex" "fnv1a64:90575f6e5a15a2b3" with GapUnblockJA79.vocabulary
