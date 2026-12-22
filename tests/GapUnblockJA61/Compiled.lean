import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA, checkpoint 4): The inscribed sphere of a simplex.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA61/article.tex --lean tests/GapUnblockJA61/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA61.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA61 "article.tex" "fnv1a64:672d95c2262a667b" with GapUnblockJA61.vocabulary
