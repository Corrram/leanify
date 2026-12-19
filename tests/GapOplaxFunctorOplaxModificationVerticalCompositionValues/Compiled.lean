import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between oplax transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorOplaxModificationVerticalCompositionValues/article.tex --lean tests/GapOplaxFunctorOplaxModificationVerticalCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorOplaxModificationVerticalCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorOplaxModificationVerticalCompositionValues "article.tex" "fnv1a64:7f5a8ff75907e9b1" with GapOplaxFunctorOplaxModificationVerticalCompositionValues.vocabulary
