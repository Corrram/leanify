import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units corresponding to automorphisms of a cyclic group.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclicAutomorphismUnits/article.tex --lean tests/GapCyclicAutomorphismUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclicAutomorphismUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclicAutomorphismUnits "article.tex" "fnv1a64:7ee324e3f8380a65" with GapCyclicAutomorphismUnits.vocabulary
