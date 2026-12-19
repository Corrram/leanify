import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A first type simplex in the product pairing has dimension one above its paired face.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialProductMatchingDimension/article.tex --lean tests/GapSimplicialProductMatchingDimension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialProductMatchingDimension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialProductMatchingDimension "article.tex" "fnv1a64:717ec7891deb5b01" with GapSimplicialProductMatchingDimension.vocabulary
