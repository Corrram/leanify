import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sums of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectSumMorphisms/article.tex --lean tests/GapDirectSumMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectSumMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectSumMorphisms "article.tex" "fnv1a64:694cb0965a9c35f8" with GapDirectSumMorphisms.vocabulary
