import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simplicial objects, triangulated and derived categories, spectral objects (agent JE): objects of a model category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE13/article.tex --lean tests/GapDeviceJE13/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE13.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE13 "article.tex" "fnv1a64:54b2cbbb2a1c5660" with GapDeviceJE13.vocabulary
