import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The diagonal in both homotopies of a saturated cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturatedCoverDiagonalValues/article.tex --lean tests/GapSaturatedCoverDiagonalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturatedCoverDiagonalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturatedCoverDiagonalValues "article.tex" "fnv1a64:556367268eef6e62" with GapSaturatedCoverDiagonalValues.vocabulary
