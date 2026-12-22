import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps from finite products of commutative monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidProductMaps/article.tex --lean tests/GapMonoidProductMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidProductMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidProductMaps "article.tex" "fnv1a64:07f90f3ccefe4dc6" with GapMonoidProductMaps.vocabulary
