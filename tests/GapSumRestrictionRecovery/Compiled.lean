import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a functor from its restrictions to the summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumRestrictionRecovery/article.tex --lean tests/GapSumRestrictionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumRestrictionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumRestrictionRecovery "article.tex" "fnv1a64:2ae8a1e4419e0041" with GapSumRestrictionRecovery.vocabulary
