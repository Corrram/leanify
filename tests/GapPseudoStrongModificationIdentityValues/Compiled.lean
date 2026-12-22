import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity of modifications between strong transformations of pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoStrongModificationIdentityValues/article.tex --lean tests/GapPseudoStrongModificationIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoStrongModificationIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoStrongModificationIdentityValues "article.tex" "fnv1a64:9e91d13cc1958411" with GapPseudoStrongModificationIdentityValues.vocabulary
