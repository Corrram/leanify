import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization for a uniquely factored left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalUniversalLeftLiftFactorizations/article.tex --lean tests/GapBicategoricalUniversalLeftLiftFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalUniversalLeftLiftFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalUniversalLeftLiftFactorizations "article.tex" "fnv1a64:e8c21979d672d408" with GapBicategoricalUniversalLeftLiftFactorizations.vocabulary
