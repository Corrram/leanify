import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): the terms and the differentials of a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE43/article.tex --lean tests/GapDeviceJE43/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE43.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE43 "article.tex" "fnv1a64:36d5210687c10ae2" with GapDeviceJE43.vocabulary
