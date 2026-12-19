import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left whiskering of modifications between oplax transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxModificationLeftWhiskeringValues/article.tex --lean tests/GapOplaxModificationLeftWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxModificationLeftWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxModificationLeftWhiskeringValues "article.tex" "fnv1a64:faa1b94d66d6d4d0" with GapOplaxModificationLeftWhiskeringValues.vocabulary
