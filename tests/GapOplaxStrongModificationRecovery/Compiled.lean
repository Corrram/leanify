import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a strong transformation modification.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxStrongModificationRecovery/article.tex --lean tests/GapOplaxStrongModificationRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxStrongModificationRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxStrongModificationRecovery "article.tex" "fnv1a64:bf125a091d844b31" with GapOplaxStrongModificationRecovery.vocabulary
