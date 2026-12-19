import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filter generation and kernels.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterOrderConnections/article.tex --lean tests/GapFilterOrderConnections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterOrderConnections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterOrderConnections "article.tex" "fnv1a64:b2ae9fb0a631ff18" with GapFilterOrderConnections.vocabulary
