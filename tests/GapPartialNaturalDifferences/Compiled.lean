import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural subtraction and comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialNaturalDifferences/article.tex --lean tests/GapPartialNaturalDifferences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialNaturalDifferences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialNaturalDifferences "article.tex" "fnv1a64:957233b2ef26f135" with GapPartialNaturalDifferences.vocabulary
