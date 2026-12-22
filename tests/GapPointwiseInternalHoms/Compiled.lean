import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal homs in products of closed monoidal categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseInternalHoms/article.tex --lean tests/GapPointwiseInternalHoms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseInternalHoms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseInternalHoms "article.tex" "fnv1a64:5df3c81e8c112c54" with GapPointwiseInternalHoms.vocabulary
