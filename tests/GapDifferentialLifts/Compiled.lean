import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor and quotient presentations of derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialLifts/article.tex --lean tests/GapDifferentialLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialLifts "article.tex" "fnv1a64:1bf1c74a28cdee1b" with GapDifferentialLifts.vocabulary
