import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugation of number field embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexPlaces/article.tex --lean tests/GapComplexPlaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexPlaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexPlaces "article.tex" "fnv1a64:2b421a0f3f7e8bf9" with GapComplexPlaces.vocabulary
