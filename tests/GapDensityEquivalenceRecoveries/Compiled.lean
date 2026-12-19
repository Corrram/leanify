import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of density from the universal cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapDensityEquivalenceRecoveries/article.tex --lean tests/GapDensityEquivalenceRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDensityEquivalenceRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDensityEquivalenceRecoveries "article.tex" "fnv1a64:43967c38fa354f5f" with GapDensityEquivalenceRecoveries.vocabulary
