import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a modification between strong transformations of pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorStrongModificationSquare/article.tex --lean tests/GapPseudofunctorStrongModificationSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorStrongModificationSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorStrongModificationSquare "article.tex" "fnv1a64:7e792353064c7432" with GapPseudofunctorStrongModificationSquare.vocabulary
