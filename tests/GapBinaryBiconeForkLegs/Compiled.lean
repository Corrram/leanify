import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forks from the legs of a binary bicone.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiconeForkLegs/article.tex --lean tests/GapBinaryBiconeForkLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiconeForkLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiconeForkLegs "article.tex" "fnv1a64:0c0c0782e9bb0760" with GapBinaryBiconeForkLegs.vocabulary
