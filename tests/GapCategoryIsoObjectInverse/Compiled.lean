import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse functor recovers the source object of an isomorphism of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryIsoObjectInverse/article.tex --lean tests/GapCategoryIsoObjectInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryIsoObjectInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryIsoObjectInverse "article.tex" "fnv1a64:9eddf8c06beda242" with GapCategoryIsoObjectInverse.vocabulary
