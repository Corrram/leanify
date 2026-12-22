import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of a directed poset with a top element.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedColimitWithTopRecoveryValues/article.tex --lean tests/GapDirectedColimitWithTopRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedColimitWithTopRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedColimitWithTopRecoveryValues "article.tex" "fnv1a64:9d8cd6a4a7437037" with GapDirectedColimitWithTopRecoveryValues.vocabulary
