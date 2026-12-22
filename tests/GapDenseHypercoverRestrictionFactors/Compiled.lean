import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction along a factorization over a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverRestrictionFactors/article.tex --lean tests/GapDenseHypercoverRestrictionFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverRestrictionFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverRestrictionFactors "article.tex" "fnv1a64:d2416f7661c1dd61" with GapDenseHypercoverRestrictionFactors.vocabulary
