import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of left and right homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftHomologyNaturalityComparisons/article.tex --lean tests/GapLeftHomologyNaturalityComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftHomologyNaturalityComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftHomologyNaturalityComparisons "article.tex" "fnv1a64:03961a6c2670cba2" with GapLeftHomologyNaturalityComparisons.vocabulary
