import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 2): idempotent preradicals, radicals and bifibrant resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE20/article.tex --lean tests/GapDeviceJE20/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE20.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE20 "article.tex" "fnv1a64:eda4b2f559e30595" with GapDeviceJE20.vocabulary
