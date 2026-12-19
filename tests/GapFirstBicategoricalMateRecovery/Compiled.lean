import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a two cell after postcomposition adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstBicategoricalMateRecovery/article.tex --lean tests/GapFirstBicategoricalMateRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstBicategoricalMateRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstBicategoricalMateRecovery "article.tex" "fnv1a64:b314ef2cd585e987" with GapFirstBicategoricalMateRecovery.vocabulary
