import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equalizers, coequalizers and pullbacks of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetComparisons/article.tex --lean tests/GapSetComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetComparisons "article.tex" "fnv1a64:5243370f13c9eb82" with GapSetComparisons.vocabulary
