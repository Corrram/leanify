import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a transformation between Yoneda collections.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionNaturality/article.tex --lean tests/GapYonedaCollectionNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionNaturality "article.tex" "fnv1a64:a9cf2b88fe06dc89" with GapYonedaCollectionNaturality.vocabulary
