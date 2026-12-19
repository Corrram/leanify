import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a topology from closure on sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveClosureTopologyRecovery/article.tex --lean tests/GapSieveClosureTopologyRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveClosureTopologyRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveClosureTopologyRecovery "article.tex" "fnv1a64:6127268d3c80e3c4" with GapSieveClosureTopologyRecovery.vocabulary
