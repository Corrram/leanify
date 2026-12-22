import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a transformation between contravariant functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightOpTransformationRemoval/article.tex --lean tests/GapRightOpTransformationRemoval/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightOpTransformationRemoval.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightOpTransformationRemoval "article.tex" "fnv1a64:c0d796afbdfff2ed" with GapRightOpTransformationRemoval.vocabulary
