import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction modulo prime powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicReductionSums/article.tex --lean tests/GapAdicReductionSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicReductionSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicReductionSums "article.tex" "fnv1a64:ab0dcec005a46fda" with GapAdicReductionSums.vocabulary
