import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left unitor assembled from bicategory coherence data is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryUnitorInverse/article.tex --lean tests/GapBicategoryUnitorInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryUnitorInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryUnitorInverse "article.tex" "fnv1a64:bdc63b16b5743869" with GapBicategoryUnitorInverse.vocabulary
