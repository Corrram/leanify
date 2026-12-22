import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identifying the counit on a presheaf over representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionCounitComponents/article.tex --lean tests/GapYonedaCollectionCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionCounitComponents "article.tex" "fnv1a64:f55657aacb605976" with GapYonedaCollectionCounitComponents.vocabulary
