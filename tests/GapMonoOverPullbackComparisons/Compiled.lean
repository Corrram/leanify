import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverPullbackComparisons/article.tex --lean tests/GapMonoOverPullbackComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverPullbackComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverPullbackComparisons "article.tex" "fnv1a64:a4e51f37daa7983b" with GapMonoOverPullbackComparisons.vocabulary
