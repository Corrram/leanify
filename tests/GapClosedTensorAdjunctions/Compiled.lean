import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction for a closed object.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedTensorAdjunctions/article.tex --lean tests/GapClosedTensorAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedTensorAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedTensorAdjunctions "article.tex" "fnv1a64:b2a42eff06366460" with GapClosedTensorAdjunctions.vocabulary
