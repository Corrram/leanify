import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passage to underlying categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedFamilies/article.tex --lean tests/GapEnrichedFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedFamilies "article.tex" "fnv1a64:75b22ea330e7d0cc" with GapEnrichedFamilies.vocabulary
