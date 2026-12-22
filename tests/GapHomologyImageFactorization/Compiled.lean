import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization of the cycle to opcycle map.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyImageFactorization/article.tex --lean tests/GapHomologyImageFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyImageFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyImageFactorization "article.tex" "fnv1a64:6611244f63673479" with GapHomologyImageFactorization.vocabulary
