import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of identity in a category of left resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftResolutionUnderlyingIdentity/article.tex --lean tests/GapLeftResolutionUnderlyingIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftResolutionUnderlyingIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftResolutionUnderlyingIdentity "article.tex" "fnv1a64:9c7ecef311a2036f" with GapLeftResolutionUnderlyingIdentity.vocabulary
