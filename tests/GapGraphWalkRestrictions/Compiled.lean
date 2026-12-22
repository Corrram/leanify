import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Walks inside their supporting subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphWalkRestrictions/article.tex --lean tests/GapGraphWalkRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphWalkRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphWalkRestrictions "article.tex" "fnv1a64:69e7701ff4723941" with GapGraphWalkRestrictions.vocabulary
