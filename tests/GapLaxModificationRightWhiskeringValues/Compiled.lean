import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right whiskering of modifications between lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxModificationRightWhiskeringValues/article.tex --lean tests/GapLaxModificationRightWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxModificationRightWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxModificationRightWhiskeringValues "article.tex" "fnv1a64:6bfa7c6b88e148d6" with GapLaxModificationRightWhiskeringValues.vocabulary
