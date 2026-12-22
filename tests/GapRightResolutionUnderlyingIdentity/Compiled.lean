import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of identity in a category of right resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightResolutionUnderlyingIdentity/article.tex --lean tests/GapRightResolutionUnderlyingIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightResolutionUnderlyingIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightResolutionUnderlyingIdentity "article.tex" "fnv1a64:4250974106f79582" with GapRightResolutionUnderlyingIdentity.vocabulary
