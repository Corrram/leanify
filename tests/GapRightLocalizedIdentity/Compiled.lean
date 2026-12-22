import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity in the right multiplicative closure induces the identity map.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLocalizedIdentity/article.tex --lean tests/GapRightLocalizedIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLocalizedIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLocalizedIdentity "article.tex" "fnv1a64:e9979353ebb2d8e9" with GapRightLocalizedIdentity.vocabulary
