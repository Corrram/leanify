import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mates of identity comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointIdentityMates/article.tex --lean tests/GapAdjointIdentityMates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointIdentityMates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointIdentityMates "article.tex" "fnv1a64:36051be7d7b9f75c" with GapAdjointIdentityMates.vocabulary
