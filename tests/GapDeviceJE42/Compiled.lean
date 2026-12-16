import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): simplicial homotopies and morphisms of triangles.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE42/article.tex --lean tests/GapDeviceJE42/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE42.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE42 "article.tex" "fnv1a64:ee71a52e26724c63" with GapDeviceJE42.vocabulary
