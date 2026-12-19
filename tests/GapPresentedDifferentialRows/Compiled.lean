import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebra relations and differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedDifferentialRows/article.tex --lean tests/GapPresentedDifferentialRows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedDifferentialRows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedDifferentialRows "article.tex" "fnv1a64:ef1b383fa50fd6ca" with GapPresentedDifferentialRows.vocabulary
