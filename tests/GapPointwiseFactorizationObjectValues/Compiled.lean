import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Middle objects in a pointwise functorial factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseFactorizationObjectValues/article.tex --lean tests/GapPointwiseFactorizationObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseFactorizationObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseFactorizationObjectValues "article.tex" "fnv1a64:104abeb26440f4bb" with GapPointwiseFactorizationObjectValues.vocabulary
