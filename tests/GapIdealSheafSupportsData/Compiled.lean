import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Zero loci on affine opens.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealSheafSupportsData/article.tex --lean tests/GapIdealSheafSupportsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealSheafSupportsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealSheafSupportsData "article.tex" "fnv1a64:d2e0b09e5b08992b" with GapIdealSheafSupportsData.vocabulary
