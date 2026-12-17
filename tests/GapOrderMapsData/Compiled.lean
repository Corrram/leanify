import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complete meets, flags and cofinal sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderMapsData/article.tex --lean tests/GapOrderMapsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderMapsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderMapsData "article.tex" "fnv1a64:ef4aa88df78df19d" with GapOrderMapsData.vocabulary
