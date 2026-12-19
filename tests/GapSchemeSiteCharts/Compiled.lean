import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine charts and relative gluing.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeSiteCharts/article.tex --lean tests/GapSchemeSiteCharts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeSiteCharts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeSiteCharts "article.tex" "fnv1a64:715e23e99e983b7c" with GapSchemeSiteCharts.vocabulary
