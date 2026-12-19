import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of cofans.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofanApexComparisons/article.tex --lean tests/GapCofanApexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofanApexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofanApexComparisons "article.tex" "fnv1a64:87a1bfd440fd8b8e" with GapCofanApexComparisons.vocabulary
