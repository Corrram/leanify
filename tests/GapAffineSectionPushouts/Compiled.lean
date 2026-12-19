import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections over a pullback of affine opens.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSectionPushouts/article.tex --lean tests/GapAffineSectionPushouts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSectionPushouts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSectionPushouts "article.tex" "fnv1a64:995a28e787c3d410" with GapAffineSectionPushouts.vocabulary
