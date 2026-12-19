import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an identity cell on a path.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryIdentityLiftValues/article.tex --lean tests/GapFreeBicategoryIdentityLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryIdentityLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryIdentityLiftValues "article.tex" "fnv1a64:5a9e9ad1c78806cf" with GapFreeBicategoryIdentityLiftValues.vocabulary
