import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of a directed poset.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedColimitRecoveryValues/article.tex --lean tests/GapDirectedColimitRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedColimitRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedColimitRecoveryValues "article.tex" "fnv1a64:4fb3b90f68571eaa" with GapDirectedColimitRecoveryValues.vocabulary
