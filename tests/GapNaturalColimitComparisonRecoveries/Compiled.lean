import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The colimit isomorphism of naturally isomorphic diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalColimitComparisonRecoveries/article.tex --lean tests/GapNaturalColimitComparisonRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalColimitComparisonRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalColimitComparisonRecoveries "article.tex" "fnv1a64:e2442c962bab829a" with GapNaturalColimitComparisonRecoveries.vocabulary
