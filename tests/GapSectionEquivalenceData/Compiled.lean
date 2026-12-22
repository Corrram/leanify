import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections over disjoint unions and maps onto their ranges.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionEquivalenceData/article.tex --lean tests/GapSectionEquivalenceData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionEquivalenceData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionEquivalenceData "article.tex" "fnv1a64:e13d76fbde9ed633" with GapSectionEquivalenceData.vocabulary
