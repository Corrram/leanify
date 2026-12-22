import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for filtered colimit preserving functors on fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointFiberChange/article.tex --lean tests/GapSitePointFiberChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointFiberChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointFiberChange "article.tex" "fnv1a64:027660e66498ea51" with GapSitePointFiberChange.vocabulary
