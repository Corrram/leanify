import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The boundary paths in a Mayer Vietoris square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePullbackBoundary/article.tex --lean tests/GapSitePullbackBoundary/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePullbackBoundary.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePullbackBoundary "article.tex" "fnv1a64:fa9db45847d3881e" with GapSitePullbackBoundary.vocabulary
