import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of sheaves on a site.
Regenerate the pin with

    lake exe leanify prepare tests/GapSiteSheaves/article.tex --lean tests/GapSiteSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSiteSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSiteSheaves "article.tex" "fnv1a64:dca17cbd1db2b26c" with GapSiteSheaves.vocabulary
