import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 2): Evaluations of group algebras in an algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA31/article.tex --lean tests/GapUnblockJA31/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA31.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA31 "article.tex" "fnv1a64:6c47aa38a01bd004" with GapUnblockJA31.vocabulary
