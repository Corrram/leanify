import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeImageFactorizations/article.tex --lean tests/GapTypeImageFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeImageFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeImageFactorizations "article.tex" "fnv1a64:9653417c2d0f695e" with GapTypeImageFactorizations.vocabulary
