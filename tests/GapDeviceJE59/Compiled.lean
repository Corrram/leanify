import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): exact functors and extra degeneracies in categories of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE59/article.tex --lean tests/GapDeviceJE59/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE59.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE59 "article.tex" "fnv1a64:a0f7892e6fb2e013" with GapDeviceJE59.vocabulary
