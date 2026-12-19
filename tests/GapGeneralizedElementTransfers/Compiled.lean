import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting generalized elements of internal monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneralizedElementTransfers/article.tex --lean tests/GapGeneralizedElementTransfers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneralizedElementTransfers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneralizedElementTransfers "article.tex" "fnv1a64:396dc95905b019f8" with GapGeneralizedElementTransfers.vocabulary
