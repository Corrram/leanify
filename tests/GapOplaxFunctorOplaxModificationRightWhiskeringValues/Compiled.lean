import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right whiskering of modifications between oplax transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorOplaxModificationRightWhiskeringValues/article.tex --lean tests/GapOplaxFunctorOplaxModificationRightWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorOplaxModificationRightWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorOplaxModificationRightWhiskeringValues "article.tex" "fnv1a64:3d08d8a7301f4546" with GapOplaxFunctorOplaxModificationRightWhiskeringValues.vocabulary
