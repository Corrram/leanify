import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left whiskering of modifications between lax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxModificationLeftWhiskeringValues/article.tex --lean tests/GapLaxModificationLeftWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxModificationLeftWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxModificationLeftWhiskeringValues "article.tex" "fnv1a64:e7dedc9ba43ec989" with GapLaxModificationLeftWhiskeringValues.vocabulary
