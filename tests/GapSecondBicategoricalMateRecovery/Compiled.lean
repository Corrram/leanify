import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a two cell after precomposition adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapSecondBicategoricalMateRecovery/article.tex --lean tests/GapSecondBicategoricalMateRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSecondBicategoricalMateRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSecondBicategoricalMateRecovery "article.tex" "fnv1a64:7df2412b5b5ca05e" with GapSecondBicategoricalMateRecovery.vocabulary
