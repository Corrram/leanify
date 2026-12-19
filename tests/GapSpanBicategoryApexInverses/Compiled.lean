import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the induced isomorphism between apices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanBicategoryApexInverses/article.tex --lean tests/GapSpanBicategoryApexInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanBicategoryApexInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanBicategoryApexInverses "article.tex" "fnv1a64:3f05b019f920ea53" with GapSpanBicategoryApexInverses.vocabulary
