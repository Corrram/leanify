import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through colimits of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingColimitFactorizations/article.tex --lean tests/GapRingColimitFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingColimitFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingColimitFactorizations "article.tex" "fnv1a64:06f488bc0366edf4" with GapRingColimitFactorizations.vocabulary
