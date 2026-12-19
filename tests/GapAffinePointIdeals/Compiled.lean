import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation and ideals of affine points.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffinePointIdeals/article.tex --lean tests/GapAffinePointIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffinePointIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffinePointIdeals "article.tex" "fnv1a64:ea1a40afb0747e55" with GapAffinePointIdeals.vocabulary
