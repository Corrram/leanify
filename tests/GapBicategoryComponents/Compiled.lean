import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjunctions and ambient cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryComponents/article.tex --lean tests/GapBicategoryComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryComponents "article.tex" "fnv1a64:fdc073f859121704" with GapBicategoryComponents.vocabulary
