import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity composition and rebundling.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedMapIdentities/article.tex --lean tests/GapBoundedMapIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedMapIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedMapIdentities "article.tex" "fnv1a64:5ff63aefeb6ac0bf" with GapBoundedMapIdentities.vocabulary
