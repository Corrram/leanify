import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 4): the values of augmented simplicial objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE57/article.tex --lean tests/GapDeviceJE57/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE57.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE57 "article.tex" "fnv1a64:882863927900087c" with GapDeviceJE57.vocabulary
