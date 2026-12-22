import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Component formulas for adjunctions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionComponents/article.tex --lean tests/GapAdjunctionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionComponents "article.tex" "fnv1a64:3c5d62227d2d71c5" with GapAdjunctionComponents.vocabulary
