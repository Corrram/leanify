import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left resolutions in the idempotent completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiResolutionCarriers/article.tex --lean tests/GapKaroubiResolutionCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiResolutionCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiResolutionCarriers "article.tex" "fnv1a64:f389b468edd1e491" with GapKaroubiResolutionCarriers.vocabulary
