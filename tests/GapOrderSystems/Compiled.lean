import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Boolean algebras and ordered systems.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderSystems/article.tex --lean tests/GapOrderSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderSystems "article.tex" "fnv1a64:3952c5928d3c994b" with GapOrderSystems.vocabulary
