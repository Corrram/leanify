import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernel and cokernel comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianFactorizations/article.tex --lean tests/GapAbelianFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianFactorizations "article.tex" "fnv1a64:bc866ead8fe26a59" with GapAbelianFactorizations.vocabulary
