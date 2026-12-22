import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first two objects after insertion.
Regenerate the pin with

    lake exe leanify prepare tests/GapChainPrepending/article.tex --lean tests/GapChainPrepending/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChainPrepending.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChainPrepending "article.tex" "fnv1a64:877d609f6fb37f92" with GapChainPrepending.vocabulary
