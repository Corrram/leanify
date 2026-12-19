import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity of modifications between strong transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorStrongModificationIdentityValues/article.tex --lean tests/GapOplaxFunctorStrongModificationIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorStrongModificationIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorStrongModificationIdentityValues "article.tex" "fnv1a64:4deccdc3a1f70e88" with GapOplaxFunctorStrongModificationIdentityValues.vocabulary
