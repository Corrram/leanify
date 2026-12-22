import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a morphism after lifting the hom universe.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomUniverseLiftRecovery/article.tex --lean tests/GapHomUniverseLiftRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomUniverseLiftRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomUniverseLiftRecovery "article.tex" "fnv1a64:35cb0ea82f3893d0" with GapHomUniverseLiftRecovery.vocabulary
