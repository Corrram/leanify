import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection to the first factor after reassociation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanReassociationProjections/article.tex --lean tests/GapBinaryFanReassociationProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanReassociationProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanReassociationProjections "article.tex" "fnv1a64:71720f6f4dcf0b6e" with GapBinaryFanReassociationProjections.vocabulary
