import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations that the ledger had skipped as said in other words: each claim uses the existing phrase.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveredTypes4/article.tex --lean tests/GapCoveredTypes4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoveredTypes4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoveredTypes4 "article.tex" "fnv1a64:16cf66ce43375a5b" with GapCoveredTypes4.vocabulary
