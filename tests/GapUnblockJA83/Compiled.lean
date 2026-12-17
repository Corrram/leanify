import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Dirichlet inverses and Brauer equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA83/article.tex --lean tests/GapUnblockJA83/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA83.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "numbers"]

#leanify_article GapUnblockJA83 "article.tex" "fnv1a64:25eb827bad5e443e" with GapUnblockJA83.vocabulary
