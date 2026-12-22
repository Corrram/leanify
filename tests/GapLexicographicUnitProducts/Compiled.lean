import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units and lexicographic products.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicUnitProducts/article.tex --lean tests/GapLexicographicUnitProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicUnitProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicUnitProducts "article.tex" "fnv1a64:12bfa13e335a6ae1" with GapLexicographicUnitProducts.vocabulary
