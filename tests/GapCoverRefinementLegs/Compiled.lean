import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refining a cover preserves its multifork legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverRefinementLegs/article.tex --lean tests/GapCoverRefinementLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverRefinementLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverRefinementLegs "article.tex" "fnv1a64:8976f94038fb781b" with GapCoverRefinementLegs.vocabulary
