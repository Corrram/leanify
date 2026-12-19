import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the double swap comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleSumSwapValues/article.tex --lean tests/GapDoubleSumSwapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleSumSwapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleSumSwapValues "article.tex" "fnv1a64:567ecd8e9f36d792" with GapDoubleSumSwapValues.vocabulary
