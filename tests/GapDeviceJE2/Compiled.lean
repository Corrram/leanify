import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simplicial objects, triangulated and derived categories, spectral objects (agent JE): coskeletal simplicial objects and the Dold-Kan correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE2/article.tex --lean tests/GapDeviceJE2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE2 "article.tex" "fnv1a64:2ecad45e23ec3756" with GapDeviceJE2.vocabulary
