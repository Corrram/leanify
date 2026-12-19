import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Convergence of relations and partial functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialConvergence/article.tex --lean tests/GapPartialConvergence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialConvergence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialConvergence "article.tex" "fnv1a64:ee8edf89f3412789" with GapPartialConvergence.vocabulary
