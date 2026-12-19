import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering binary universal properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryDiagramRestorations/article.tex --lean tests/GapBinaryDiagramRestorations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryDiagramRestorations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryDiagramRestorations "article.tex" "fnv1a64:ebb6269e7cc9a420" with GapBinaryDiagramRestorations.vocabulary
