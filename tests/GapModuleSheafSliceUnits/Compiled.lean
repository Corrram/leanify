import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Adjunction on a slice site.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafSliceUnits/article.tex --lean tests/GapModuleSheafSliceUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafSliceUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafSliceUnits "article.tex" "fnv1a64:415b5ead133a6f27" with GapModuleSheafSliceUnits.vocabulary
