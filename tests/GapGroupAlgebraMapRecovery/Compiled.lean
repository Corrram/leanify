import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering group maps from bialgebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupAlgebraMapRecovery/article.tex --lean tests/GapGroupAlgebraMapRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupAlgebraMapRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupAlgebraMapRecovery "article.tex" "fnv1a64:75271811a3a6cb50" with GapGroupAlgebraMapRecovery.vocabulary
