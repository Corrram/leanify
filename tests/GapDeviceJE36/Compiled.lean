import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): homotopy classes and homotopy categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE36/article.tex --lean tests/GapDeviceJE36/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE36.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE36 "article.tex" "fnv1a64:fd5406583b7106dd" with GapDeviceJE36.vocabulary
