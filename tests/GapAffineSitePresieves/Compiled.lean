import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The site of affine opens.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSitePresieves/article.tex --lean tests/GapAffineSitePresieves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSitePresieves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSitePresieves "article.tex" "fnv1a64:35107d33bbcb1f80" with GapAffineSitePresieves.vocabulary
