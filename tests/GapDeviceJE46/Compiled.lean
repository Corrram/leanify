import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): edges of a simplicial set.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE46/article.tex --lean tests/GapDeviceJE46/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE46.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE46 "article.tex" "fnv1a64:079673d9fca4fafd" with GapDeviceJE46.vocabulary
