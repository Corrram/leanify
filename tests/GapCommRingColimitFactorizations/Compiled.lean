import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through colimits of commutative rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommRingColimitFactorizations/article.tex --lean tests/GapCommRingColimitFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommRingColimitFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommRingColimitFactorizations "article.tex" "fnv1a64:21e88ba1ef851fa2" with GapCommRingColimitFactorizations.vocabulary
