import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a modification between oplax transformations of lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorOplaxModificationSquare/article.tex --lean tests/GapLaxFunctorOplaxModificationSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorOplaxModificationSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorOplaxModificationSquare "article.tex" "fnv1a64:b9a209812972aac7" with GapLaxFunctorOplaxModificationSquare.vocabulary
