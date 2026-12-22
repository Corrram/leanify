import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a groupoid diagram after passage through the core.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoreInclusionArrowRecovery/article.tex --lean tests/GapCoreInclusionArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoreInclusionArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoreInclusionArrowRecovery "article.tex" "fnv1a64:321c251c7f9f51eb" with GapCoreInclusionArrowRecovery.vocabulary
