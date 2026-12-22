import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounds on monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverLatticeComparisons/article.tex --lean tests/GapMonoOverLatticeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverLatticeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverLatticeComparisons "article.tex" "fnv1a64:d450442c99976bec" with GapMonoOverLatticeComparisons.vocabulary
