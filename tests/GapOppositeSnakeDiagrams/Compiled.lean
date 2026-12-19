import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting morphisms under passage to the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeSnakeDiagrams/article.tex --lean tests/GapOppositeSnakeDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeSnakeDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeSnakeDiagrams "article.tex" "fnv1a64:5b67b7757d30db28" with GapOppositeSnakeDiagrams.vocabulary
