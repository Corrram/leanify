import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxModificationVerticalCompositionValues/article.tex --lean tests/GapOplaxModificationVerticalCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxModificationVerticalCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxModificationVerticalCompositionValues "article.tex" "fnv1a64:3ea157ad12a8b4dc" with GapOplaxModificationVerticalCompositionValues.vocabulary
