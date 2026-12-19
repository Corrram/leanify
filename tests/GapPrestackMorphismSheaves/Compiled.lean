import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheaves of morphisms in a prestack.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrestackMorphismSheaves/article.tex --lean tests/GapPrestackMorphismSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrestackMorphismSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrestackMorphismSheaves "article.tex" "fnv1a64:4ab1e99f350d1ade" with GapPrestackMorphismSheaves.vocabulary
