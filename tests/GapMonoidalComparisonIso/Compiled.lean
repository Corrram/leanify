import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor comparison followed by its inverse.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalComparisonIso/article.tex --lean tests/GapMonoidalComparisonIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalComparisonIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalComparisonIso "article.tex" "fnv1a64:10dd5dd11674bcdc" with GapMonoidalComparisonIso.vocabulary
