import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for a uniquely factored right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalUniversalRightLiftFactorizations/article.tex --lean tests/GapBicategoricalUniversalRightLiftFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalUniversalRightLiftFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalUniversalRightLiftFactorizations "article.tex" "fnv1a64:cde35075e9a36de1" with GapBicategoricalUniversalRightLiftFactorizations.vocabulary
