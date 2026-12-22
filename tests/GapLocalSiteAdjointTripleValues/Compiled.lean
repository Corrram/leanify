import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two adjunctions of the local site triple.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSiteAdjointTripleValues/article.tex --lean tests/GapLocalSiteAdjointTripleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSiteAdjointTripleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSiteAdjointTripleValues "article.tex" "fnv1a64:f19eebbf2e586e2f" with GapLocalSiteAdjointTripleValues.vocabulary
