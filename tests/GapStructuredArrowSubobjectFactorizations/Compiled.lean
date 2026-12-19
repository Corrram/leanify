import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a projected subobject.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowSubobjectFactorizations/article.tex --lean tests/GapStructuredArrowSubobjectFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowSubobjectFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowSubobjectFactorizations "article.tex" "fnv1a64:954a6a60954a6637" with GapStructuredArrowSubobjectFactorizations.vocabulary
