import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Leibniz adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeibnizAdjunctionTransfers/article.tex --lean tests/GapLeibnizAdjunctionTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeibnizAdjunctionTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeibnizAdjunctionTransfers "article.tex" "fnv1a64:a3011e401c0d3194" with GapLeibnizAdjunctionTransfers.vocabulary
