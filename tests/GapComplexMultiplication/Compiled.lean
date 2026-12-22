import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugation on a CM field and its units.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexMultiplication/article.tex --lean tests/GapComplexMultiplication/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexMultiplication.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexMultiplication "article.tex" "fnv1a64:53797bea0eca48c1" with GapComplexMultiplication.vocabulary
