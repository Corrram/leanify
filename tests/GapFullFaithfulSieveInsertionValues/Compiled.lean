import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of sieves along a fully faithful functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullFaithfulSieveInsertionValues/article.tex --lean tests/GapFullFaithfulSieveInsertionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullFaithfulSieveInsertionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullFaithfulSieveInsertionValues "article.tex" "fnv1a64:7d720c372edc37ed" with GapFullFaithfulSieveInsertionValues.vocabulary
