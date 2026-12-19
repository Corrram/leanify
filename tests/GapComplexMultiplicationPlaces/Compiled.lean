import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugation and places in CM fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexMultiplicationPlaces/article.tex --lean tests/GapComplexMultiplicationPlaces/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexMultiplicationPlaces.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexMultiplicationPlaces "article.tex" "fnv1a64:496d5945d89f7055" with GapComplexMultiplicationPlaces.vocabulary
