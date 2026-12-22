import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality reverses the order on subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianSubobjectOrderReversal/article.tex --lean tests/GapAbelianSubobjectOrderReversal/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianSubobjectOrderReversal.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianSubobjectOrderReversal "article.tex" "fnv1a64:df6a7ea854e28963" with GapAbelianSubobjectOrderReversal.vocabulary
