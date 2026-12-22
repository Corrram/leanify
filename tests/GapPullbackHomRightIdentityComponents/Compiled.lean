import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fixed domain of the pullback hom comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackHomRightIdentityComponents/article.tex --lean tests/GapPullbackHomRightIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackHomRightIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackHomRightIdentityComponents "article.tex" "fnv1a64:5be584e538944dd6" with GapPullbackHomRightIdentityComponents.vocabulary
