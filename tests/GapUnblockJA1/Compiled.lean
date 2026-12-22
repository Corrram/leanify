import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The types that blocked rows of the ledger, team A (batch JA): Group algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnblockJA1/article.tex --lean tests/GapUnblockJA1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnblockJA1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnblockJA1 "article.tex" "fnv1a64:94452dc71d7ec8e5" with GapUnblockJA1.vocabulary
