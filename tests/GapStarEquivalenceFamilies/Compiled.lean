import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Star equivalence families.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarEquivalenceFamilies/article.tex --lean tests/GapStarEquivalenceFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarEquivalenceFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarEquivalenceFamilies "article.tex" "fnv1a64:7f14a49c4aadb8b5" with GapStarEquivalenceFamilies.vocabulary
