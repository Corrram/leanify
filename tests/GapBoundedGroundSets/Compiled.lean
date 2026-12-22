import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounded independence axioms.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedGroundSets/article.tex --lean tests/GapBoundedGroundSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedGroundSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedGroundSets "article.tex" "fnv1a64:a628c696cfeb9e61" with GapBoundedGroundSets.vocabulary
