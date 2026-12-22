import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the essential image witness comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapEssentialImageComparisonInverses/article.tex --lean tests/GapEssentialImageComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEssentialImageComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEssentialImageComparisonInverses "article.tex" "fnv1a64:4d441ef26042109c" with GapEssentialImageComparisonInverses.vocabulary
