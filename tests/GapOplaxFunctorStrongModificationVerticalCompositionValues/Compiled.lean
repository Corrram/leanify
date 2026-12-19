import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between strong transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorStrongModificationVerticalCompositionValues/article.tex --lean tests/GapOplaxFunctorStrongModificationVerticalCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorStrongModificationVerticalCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorStrongModificationVerticalCompositionValues "article.tex" "fnv1a64:f47f5a95cd2e6742" with GapOplaxFunctorStrongModificationVerticalCompositionValues.vocabulary
