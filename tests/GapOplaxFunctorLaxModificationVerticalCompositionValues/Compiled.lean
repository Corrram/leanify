import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between lax transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorLaxModificationVerticalCompositionValues/article.tex --lean tests/GapOplaxFunctorLaxModificationVerticalCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorLaxModificationVerticalCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorLaxModificationVerticalCompositionValues "article.tex" "fnv1a64:12326ad2e22a320c" with GapOplaxFunctorLaxModificationVerticalCompositionValues.vocabulary
