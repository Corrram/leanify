import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products over localized scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorLocalization/article.tex --lean tests/GapTensorLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorLocalization "article.tex" "fnv1a64:356a1fb15c0729f2" with GapTensorLocalization.vocabulary
