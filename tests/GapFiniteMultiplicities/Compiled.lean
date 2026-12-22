import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cardinalities and finite multiplicities.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteMultiplicities/article.tex --lean tests/GapFiniteMultiplicities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteMultiplicities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteMultiplicities "article.tex" "fnv1a64:d8a9512ce58a9ef1" with GapFiniteMultiplicities.vocabulary
