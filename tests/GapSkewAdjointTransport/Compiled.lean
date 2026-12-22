import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of skew adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkewAdjointTransport/article.tex --lean tests/GapSkewAdjointTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkewAdjointTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkewAdjointTransport "article.tex" "fnv1a64:6e96c7ecc8469547" with GapSkewAdjointTransport.vocabulary
