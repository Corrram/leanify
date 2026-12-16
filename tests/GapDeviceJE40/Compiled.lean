import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homological algebra and simplicial sets (agent JE, checkpoint 3): generators and relations of the simplex category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceJE40/article.tex --lean tests/GapDeviceJE40/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceJE40.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceJE40 "article.tex" "fnv1a64:3f67c260e734ed6d" with GapDeviceJE40.vocabulary
