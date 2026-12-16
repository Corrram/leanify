import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Trivial extensions, differentials and projective points.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA13/article.tex --lean tests/GapUnblockJA13/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA13.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA13 "article.tex" "fnv1a64:e1e2175544acd23a" with GapUnblockJA13.vocabulary
