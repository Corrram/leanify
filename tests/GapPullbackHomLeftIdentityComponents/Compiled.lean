import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fixed domain of the pullback hom comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackHomLeftIdentityComponents/article.tex --lean tests/GapPullbackHomLeftIdentityComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackHomLeftIdentityComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackHomLeftIdentityComponents "article.tex" "fnv1a64:d1030c5b8699e861" with GapPullbackHomLeftIdentityComponents.vocabulary
