import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simplicial objects, triangulated and derived categories, spectral objects (agent JE): t-structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE6/article.tex --lean tests/GapDeviceJE6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE6 "article.tex" "fnv1a64:b6fbc1e43cd6e0c8" with GapDeviceJE6.vocabulary
