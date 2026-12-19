import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery after shrinking hom sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkHomRecovery/article.tex --lean tests/GapShrunkHomRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkHomRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkHomRecovery "article.tex" "fnv1a64:67cb9f2b542f6a25" with GapShrunkHomRecovery.vocabulary
