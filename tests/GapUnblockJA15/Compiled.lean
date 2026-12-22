import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Archimedean classes, associates and congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA15/article.tex --lean tests/GapUnblockJA15/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA15.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA15 "article.tex" "fnv1a64:3e0011ee9f7194f5" with GapUnblockJA15.vocabulary
