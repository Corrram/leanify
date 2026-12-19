import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent for a cover by cardinal directed subposets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedPosetCoverDescents/article.tex --lean tests/GapDirectedPosetCoverDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedPosetCoverDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedPosetCoverDescents "article.tex" "fnv1a64:05d907528bff82cd" with GapDirectedPosetCoverDescents.vocabulary
