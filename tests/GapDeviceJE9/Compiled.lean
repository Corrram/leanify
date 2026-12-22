import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simplicial objects, triangulated and derived categories, spectral objects (agent JE): spectral objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE9/article.tex --lean tests/GapDeviceJE9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE9 "article.tex" "fnv1a64:f668de485719597a" with GapDeviceJE9.vocabulary
