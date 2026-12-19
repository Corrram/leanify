import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting arrows along an equality of object properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapEqualSubcategoryArrowTransport/article.tex --lean tests/GapEqualSubcategoryArrowTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEqualSubcategoryArrowTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEqualSubcategoryArrowTransport "article.tex" "fnv1a64:6d93e49ff965cbaa" with GapEqualSubcategoryArrowTransport.vocabulary
