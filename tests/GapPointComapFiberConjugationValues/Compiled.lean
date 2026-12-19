import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugacy of the fiber and skyscraper comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointComapFiberConjugationValues/article.tex --lean tests/GapPointComapFiberConjugationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointComapFiberConjugationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointComapFiberConjugationValues "article.tex" "fnv1a64:4bd412cd7a23a8d2" with GapPointComapFiberConjugationValues.vocabulary
