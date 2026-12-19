import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite generation under an action.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentingStableSets/article.tex --lean tests/GapPresentingStableSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentingStableSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentingStableSets "article.tex" "fnv1a64:3596d5240ed80c50" with GapPresentingStableSets.vocabulary
