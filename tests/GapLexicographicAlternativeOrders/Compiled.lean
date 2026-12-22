import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lexicographic orders on disjoint unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicAlternativeOrders/article.tex --lean tests/GapLexicographicAlternativeOrders/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicAlternativeOrders.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicAlternativeOrders "article.tex" "fnv1a64:87c0c91870b6e9cc" with GapLexicographicAlternativeOrders.vocabulary
