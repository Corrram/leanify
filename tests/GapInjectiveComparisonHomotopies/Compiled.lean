import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injective comparison homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveComparisonHomotopies/article.tex --lean tests/GapInjectiveComparisonHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveComparisonHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveComparisonHomotopies "article.tex" "fnv1a64:4ed3a571a790a918" with GapInjectiveComparisonHomotopies.vocabulary
