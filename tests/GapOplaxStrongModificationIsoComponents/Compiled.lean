import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward component of a strong transformation modification isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxStrongModificationIsoComponents/article.tex --lean tests/GapOplaxStrongModificationIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxStrongModificationIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxStrongModificationIsoComponents "article.tex" "fnv1a64:d1b6bec764442aac" with GapOplaxStrongModificationIsoComponents.vocabulary
