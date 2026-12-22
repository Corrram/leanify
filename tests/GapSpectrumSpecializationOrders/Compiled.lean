import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime inclusion and specialization.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectrumSpecializationOrders/article.tex --lean tests/GapSpectrumSpecializationOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectrumSpecializationOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectrumSpecializationOrders "article.tex" "fnv1a64:4baf4741876607d5" with GapSpectrumSpecializationOrders.vocabulary
