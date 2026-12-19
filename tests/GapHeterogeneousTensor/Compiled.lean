import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A change of the tensor base.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeterogeneousTensor/article.tex --lean tests/GapHeterogeneousTensor/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeterogeneousTensor.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeterogeneousTensor "article.tex" "fnv1a64:709390c09fda2fcc" with GapHeterogeneousTensor.vocabulary
