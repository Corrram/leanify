import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise colimits of short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortComplexColimitComparisons/article.tex --lean tests/GapShortComplexColimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortComplexColimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortComplexColimitComparisons "article.tex" "fnv1a64:ac364549aad3eacc" with GapShortComplexColimitComparisons.vocabulary
