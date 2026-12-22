import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elementary submodels and transport.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementaryModelData/article.tex --lean tests/GapElementaryModelData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementaryModelData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementaryModelData "article.tex" "fnv1a64:86c8f9e3737408b0" with GapElementaryModelData.vocabulary
