import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorisation through a universal structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowUniversalFactors/article.tex --lean tests/GapStructuredArrowUniversalFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowUniversalFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowUniversalFactors "article.tex" "fnv1a64:da76cf6440f09b7b" with GapStructuredArrowUniversalFactors.vocabulary
