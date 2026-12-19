import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the Yoneda collection unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionUnitComponents/article.tex --lean tests/GapYonedaCollectionUnitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionUnitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionUnitComponents "article.tex" "fnv1a64:728c4e27b9403c84" with GapYonedaCollectionUnitComponents.vocabulary
