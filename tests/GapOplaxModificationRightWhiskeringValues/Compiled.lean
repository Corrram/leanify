import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right whiskering of modifications between oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxModificationRightWhiskeringValues/article.tex --lean tests/GapOplaxModificationRightWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxModificationRightWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxModificationRightWhiskeringValues "article.tex" "fnv1a64:5dff1ef72a4d9f6d" with GapOplaxModificationRightWhiskeringValues.vocabulary
