import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise limits of short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortComplexLimitComparisons/article.tex --lean tests/GapShortComplexLimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortComplexLimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortComplexLimitComparisons "article.tex" "fnv1a64:66c9fab13677cc34" with GapShortComplexLimitComparisons.vocabulary
