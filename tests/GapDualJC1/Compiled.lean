import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC2): the duals of sets under a relation, filters along relations and partial maps, limits along ultrafilters.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualJC1/article.tex --lean tests/GapDualJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualJC1 "article.tex" "fnv1a64:f4b98d5353d97f98" with GapDualJC1.vocabulary
