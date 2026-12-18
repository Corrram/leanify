import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indexed sections and covering arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapSiteIndices/article.tex --lean tests/GapSiteIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSiteIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSiteIndices "article.tex" "fnv1a64:aa52f2a482afe118" with GapSiteIndices.vocabulary
