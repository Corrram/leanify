import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simplicial objects, triangulated and derived categories, spectral objects (agent JE): functors of derived categories and bounded below complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE8/article.tex --lean tests/GapDeviceJE8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE8 "article.tex" "fnv1a64:99f5a9ace328ce54" with GapDeviceJE8.vocabulary
