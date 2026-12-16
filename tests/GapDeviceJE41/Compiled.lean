import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): augmented chain complexes and homotopy equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE41/article.tex --lean tests/GapDeviceJE41/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE41.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE41 "article.tex" "fnv1a64:06c8688373bbe005" with GapDeviceJE41.vocabulary
