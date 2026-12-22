import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering filters and kernels.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedFilterChoices/article.tex --lean tests/GapClosedFilterChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedFilterChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedFilterChoices "article.tex" "fnv1a64:9c5c495b88403557" with GapClosedFilterChoices.vocabulary
