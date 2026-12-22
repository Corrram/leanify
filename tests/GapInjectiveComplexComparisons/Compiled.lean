import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounded below complexes of injectives.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveComplexComparisons/article.tex --lean tests/GapInjectiveComplexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveComplexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveComplexComparisons "article.tex" "fnv1a64:91d0bc7ed267f584" with GapInjectiveComplexComparisons.vocabulary
