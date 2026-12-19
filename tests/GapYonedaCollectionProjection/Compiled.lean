import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base coordinate of a Yoneda collection.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionProjection/article.tex --lean tests/GapYonedaCollectionProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionProjection "article.tex" "fnv1a64:af4af54b69415573" with GapYonedaCollectionProjection.vocabulary
