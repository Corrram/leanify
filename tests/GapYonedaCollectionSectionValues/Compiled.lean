import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a map on the section of a Yoneda collection.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaCollectionSectionValues/article.tex --lean tests/GapYonedaCollectionSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaCollectionSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaCollectionSectionValues "article.tex" "fnv1a64:289e39f11ab87eff" with GapYonedaCollectionSectionValues.vocabulary
