import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a strong modification between pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoStrongModificationRecovery/article.tex --lean tests/GapPseudoStrongModificationRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoStrongModificationRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoStrongModificationRecovery "article.tex" "fnv1a64:2f28e9f3d7aa5906" with GapPseudoStrongModificationRecovery.vocabulary
