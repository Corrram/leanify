import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Type vectors and polynomial functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeVectorData/article.tex --lean tests/GapTypeVectorData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeVectorData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeVectorData "article.tex" "fnv1a64:63e59660351b5656" with GapTypeVectorData.vocabulary
