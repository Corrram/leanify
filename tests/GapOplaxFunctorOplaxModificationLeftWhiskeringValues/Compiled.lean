import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left whiskering of modifications between oplax transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorOplaxModificationLeftWhiskeringValues/article.tex --lean tests/GapOplaxFunctorOplaxModificationLeftWhiskeringValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorOplaxModificationLeftWhiskeringValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorOplaxModificationLeftWhiskeringValues "article.tex" "fnv1a64:57f1a24a9aabf67b" with GapOplaxFunctorOplaxModificationLeftWhiskeringValues.vocabulary
