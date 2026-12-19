import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of an individual colimit of a fixed shape.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitShapePreservation/article.tex --lean tests/GapColimitShapePreservation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitShapePreservation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitShapePreservation "article.tex" "fnv1a64:b11c62f24c244e72" with GapColimitShapePreservation.vocabulary
