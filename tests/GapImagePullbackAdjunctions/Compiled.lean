import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct and inverse images.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagePullbackAdjunctions/article.tex --lean tests/GapImagePullbackAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagePullbackAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagePullbackAdjunctions "article.tex" "fnv1a64:174a7fecadacff25" with GapImagePullbackAdjunctions.vocabulary
