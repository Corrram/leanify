import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elimination on a pair of quotient classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientPairElimination/article.tex --lean tests/GapQuotientPairElimination/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientPairElimination.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientPairElimination "article.tex" "fnv1a64:962df534342d58f0" with GapQuotientPairElimination.vocabulary
