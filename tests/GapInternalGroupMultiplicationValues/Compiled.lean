import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication in the internal group associated to a commutative group.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGroupMultiplicationValues/article.tex --lean tests/GapInternalGroupMultiplicationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGroupMultiplicationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGroupMultiplicationValues "article.tex" "fnv1a64:7d338cee19cf4d6c" with GapInternalGroupMultiplicationValues.vocabulary
