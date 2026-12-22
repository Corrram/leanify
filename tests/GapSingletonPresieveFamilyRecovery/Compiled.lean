import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a family on a singleton presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonPresieveFamilyRecovery/article.tex --lean tests/GapSingletonPresieveFamilyRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonPresieveFamilyRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonPresieveFamilyRecovery "article.tex" "fnv1a64:6793c84263ece7ed" with GapSingletonPresieveFamilyRecovery.vocabulary
