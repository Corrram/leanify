import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxModificationVerticalCompositionValues/article.tex --lean tests/GapLaxModificationVerticalCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxModificationVerticalCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxModificationVerticalCompositionValues "article.tex" "fnv1a64:a498c42e664a39dd" with GapLaxModificationVerticalCompositionValues.vocabulary
