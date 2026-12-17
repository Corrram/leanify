import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): functors to a category of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE56/article.tex --lean tests/GapDeviceJE56/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE56.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE56 "article.tex" "fnv1a64:29ab4e06da26e3bb" with GapDeviceJE56.vocabulary
