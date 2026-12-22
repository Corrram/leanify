import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homomorphisms out of free products.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeProductMaps/article.tex --lean tests/GapFreeProductMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeProductMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeProductMaps "article.tex" "fnv1a64:6d2aa5b77fda311a" with GapFreeProductMaps.vocabulary
