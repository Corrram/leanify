import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back monoid algebra coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidSeriesPullbacks/article.tex --lean tests/GapMonoidSeriesPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidSeriesPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidSeriesPullbacks "article.tex" "fnv1a64:d944d68ec202f2dd" with GapMonoidSeriesPullbacks.vocabulary
