import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying inverse of an isomorphism in an induced bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedBicategoryIsoValues/article.tex --lean tests/GapInducedBicategoryIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedBicategoryIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedBicategoryIsoValues "article.tex" "fnv1a64:fb35d27443f37f77" with GapInducedBicategoryIsoValues.vocabulary
