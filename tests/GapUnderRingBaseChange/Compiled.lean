import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Change of base under a commutative ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderRingBaseChange/article.tex --lean tests/GapUnderRingBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderRingBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderRingBaseChange "article.tex" "fnv1a64:93b8b6c8c523d4ad" with GapUnderRingBaseChange.vocabulary
