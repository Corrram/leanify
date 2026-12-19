import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stalk complexes in the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapStalkQuotientObjects/article.tex --lean tests/GapStalkQuotientObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStalkQuotientObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStalkQuotientObjects "article.tex" "fnv1a64:ebe9debf88bc01a5" with GapStalkQuotientObjects.vocabulary
