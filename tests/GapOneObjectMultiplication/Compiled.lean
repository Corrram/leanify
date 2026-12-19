import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in the category of a monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneObjectMultiplication/article.tex --lean tests/GapOneObjectMultiplication/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneObjectMultiplication.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneObjectMultiplication "article.tex" "fnv1a64:6ccc3619f0ef1dc2" with GapOneObjectMultiplication.vocabulary
