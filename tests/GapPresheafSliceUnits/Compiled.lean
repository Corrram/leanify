import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two reconstructions by Yoneda.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafSliceUnits/article.tex --lean tests/GapPresheafSliceUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafSliceUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafSliceUnits "article.tex" "fnv1a64:7cae675ed2b16725" with GapPresheafSliceUnits.vocabulary
