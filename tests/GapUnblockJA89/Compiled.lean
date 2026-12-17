import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 5): Orientations and the volume form.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA89/article.tex --lean tests/GapUnblockJA89/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA89.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA89 "article.tex" "fnv1a64:56ebe969cd1deb97" with GapUnblockJA89.vocabulary
