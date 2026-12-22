import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the contractible triangle comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeContractibleComparisons/article.tex --lean tests/GapOppositeContractibleComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeContractibleComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeContractibleComparisons "article.tex" "fnv1a64:86bb5cf53890bd14" with GapOppositeContractibleComparisons.vocabulary
