import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension and adic powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicLinearTensorMaps/article.tex --lean tests/GapAdicLinearTensorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicLinearTensorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicLinearTensorMaps "article.tex" "fnv1a64:be691e56f75c3fdb" with GapAdicLinearTensorMaps.vocabulary
