import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of sieves along a monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoSieveInsertionValues/article.tex --lean tests/GapMonoSieveInsertionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoSieveInsertionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoSieveInsertionValues "article.tex" "fnv1a64:4f9a773701295e1b" with GapMonoSieveInsertionValues.vocabulary
