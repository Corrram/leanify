import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A nonzero residual correction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorrectedContinuants/article.tex --lean tests/GapCorrectedContinuants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorrectedContinuants.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorrectedContinuants "article.tex" "fnv1a64:6a35bf76c5c880bc" with GapCorrectedContinuants.vocabulary
