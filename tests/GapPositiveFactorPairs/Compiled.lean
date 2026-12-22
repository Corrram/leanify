import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered factor pairs of positive integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPositiveFactorPairs/article.tex --lean tests/GapPositiveFactorPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPositiveFactorPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPositiveFactorPairs "article.tex" "fnv1a64:66bd35b8b7b90f95" with GapPositiveFactorPairs.vocabulary
