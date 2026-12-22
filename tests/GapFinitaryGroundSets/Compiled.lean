import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finitary independence axioms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinitaryGroundSets/article.tex --lean tests/GapFinitaryGroundSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinitaryGroundSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinitaryGroundSets "article.tex" "fnv1a64:8e4cb79a383253cd" with GapFinitaryGroundSets.vocabulary
