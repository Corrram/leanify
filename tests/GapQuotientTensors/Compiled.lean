import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension of quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientTensors/article.tex --lean tests/GapQuotientTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientTensors "article.tex" "fnv1a64:f1841c2269f67c56" with GapQuotientTensors.vocabulary
