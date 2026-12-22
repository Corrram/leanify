import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The initial map of a factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFactorisationInitialLegValues/article.tex --lean tests/GapFactorisationInitialLegValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFactorisationInitialLegValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFactorisationInitialLegValues "article.tex" "fnv1a64:ef32a8bea78259a6" with GapFactorisationInitialLegValues.vocabulary
