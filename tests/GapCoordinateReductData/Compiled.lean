import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between real coordinate algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoordinateReductData/article.tex --lean tests/GapCoordinateReductData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoordinateReductData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoordinateReductData "article.tex" "fnv1a64:e184a7cac4cf1452" with GapCoordinateReductData.vocabulary
