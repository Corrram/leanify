import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reflected affine chord ordinate.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineChordOrdinateFormulas/article.tex --lean tests/GapAffineChordOrdinateFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineChordOrdinateFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineChordOrdinateFormulas "article.tex" "fnv1a64:2e4975f1cc4af331" with GapAffineChordOrdinateFormulas.vocabulary
