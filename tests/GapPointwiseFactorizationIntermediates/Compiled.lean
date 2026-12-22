import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise evaluation of a functorial factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseFactorizationIntermediates/article.tex --lean tests/GapPointwiseFactorizationIntermediates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseFactorizationIntermediates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseFactorizationIntermediates "article.tex" "fnv1a64:65fae5914f66219b" with GapPointwiseFactorizationIntermediates.vocabulary
