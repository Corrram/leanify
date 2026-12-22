import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Free abelian groups and free commutative rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA14/article.tex --lean tests/GapUnblockJA14/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA14.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA14 "article.tex" "fnv1a64:a22fb26ee7455596" with GapUnblockJA14.vocabulary
