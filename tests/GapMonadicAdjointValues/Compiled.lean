import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free and cofree values.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadicAdjointValues/article.tex --lean tests/GapMonadicAdjointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadicAdjointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadicAdjointValues "article.tex" "fnv1a64:cc18c52fad68401a" with GapMonadicAdjointValues.vocabulary
