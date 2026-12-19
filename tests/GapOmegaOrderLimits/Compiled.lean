import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and equalizers of countably complete orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapOmegaOrderLimits/article.tex --lean tests/GapOmegaOrderLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOmegaOrderLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOmegaOrderLimits "article.tex" "fnv1a64:5fee56371487ead4" with GapOmegaOrderLimits.vocabulary
