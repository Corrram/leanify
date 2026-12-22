import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Periodic Dirichlet series in the half plane of convergence.
Regenerate the pin with

    lake exe leanify prepare tests/GapPeriodicSeries/article.tex --lean tests/GapPeriodicSeries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPeriodicSeries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPeriodicSeries "article.tex" "fnv1a64:07078f54a5f6396d" with GapPeriodicSeries.vocabulary
