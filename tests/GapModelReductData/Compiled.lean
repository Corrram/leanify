import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying structure of a model.
Regenerate the pin with

    lake exe leanify prepare tests/GapModelReductData/article.tex --lean tests/GapModelReductData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModelReductData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModelReductData "article.tex" "fnv1a64:0a0837536b76daef" with GapModelReductData.vocabulary
