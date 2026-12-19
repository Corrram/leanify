import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences acting on formal integer sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianSumRelabeling/article.tex --lean tests/GapAbelianSumRelabeling/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianSumRelabeling.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianSumRelabeling "article.tex" "fnv1a64:3871fb230bc86a2d" with GapAbelianSumRelabeling.vocabulary
