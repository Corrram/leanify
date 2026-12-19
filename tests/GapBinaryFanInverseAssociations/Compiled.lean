import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The last projection after inverse reassociation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanInverseAssociations/article.tex --lean tests/GapBinaryFanInverseAssociations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanInverseAssociations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanInverseAssociations "article.tex" "fnv1a64:bd555918f701fed6" with GapBinaryFanInverseAssociations.vocabulary
