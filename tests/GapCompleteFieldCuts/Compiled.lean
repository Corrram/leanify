import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical ordered field maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteFieldCuts/article.tex --lean tests/GapCompleteFieldCuts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteFieldCuts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteFieldCuts "article.tex" "fnv1a64:b9071cb1b268c554" with GapCompleteFieldCuts.vocabulary
