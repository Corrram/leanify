import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Zero arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroArrowFactorizations/article.tex --lean tests/GapZeroArrowFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroArrowFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroArrowFactorizations "article.tex" "fnv1a64:c338a3f1c487950a" with GapZeroArrowFactorizations.vocabulary
