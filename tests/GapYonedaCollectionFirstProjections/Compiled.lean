import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariance of the Yoneda collection index.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionFirstProjections/article.tex --lean tests/GapYonedaCollectionFirstProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionFirstProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionFirstProjections "article.tex" "fnv1a64:840b77a7460a53d1" with GapYonedaCollectionFirstProjections.vocabulary
