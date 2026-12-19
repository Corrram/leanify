import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a morphism between points of a site.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointNaturality/article.tex --lean tests/GapSitePointNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointNaturality "article.tex" "fnv1a64:f7318c4c742d7fcc" with GapSitePointNaturality.vocabulary
