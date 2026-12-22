import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Weights of a representation of a nilpotent Lie algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA85/article.tex --lean tests/GapUnblockJA85/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA85.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA85 "article.tex" "fnv1a64:3e3fb74fe0b277e0" with GapUnblockJA85.vocabulary
