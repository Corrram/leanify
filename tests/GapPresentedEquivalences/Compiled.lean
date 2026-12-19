import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedEquivalences/article.tex --lean tests/GapPresentedEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedEquivalences "article.tex" "fnv1a64:bfb35d4ae99c51a2" with GapPresentedEquivalences.vocabulary
