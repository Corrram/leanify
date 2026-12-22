import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity one-cells.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictUnits/article.tex --lean tests/GapStrictUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictUnits "article.tex" "fnv1a64:278549e0841880eb" with GapStrictUnits.vocabulary
