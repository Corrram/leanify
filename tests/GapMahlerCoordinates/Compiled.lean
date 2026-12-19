import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mahler expansions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMahlerCoordinates/article.tex --lean tests/GapMahlerCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMahlerCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMahlerCoordinates "article.tex" "fnv1a64:37a567dc92f0fb87" with GapMahlerCoordinates.vocabulary
