import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): extension classes and exact functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE49/article.tex --lean tests/GapDeviceJE49/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE49.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE49 "article.tex" "fnv1a64:69f4271cf0670358" with GapDeviceJE49.vocabulary
