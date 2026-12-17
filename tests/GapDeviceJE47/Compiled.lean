import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): the Yoneda product of extension classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE47/article.tex --lean tests/GapDeviceJE47/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE47.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE47 "article.tex" "fnv1a64:7257698e57613fef" with GapDeviceJE47.vocabulary
