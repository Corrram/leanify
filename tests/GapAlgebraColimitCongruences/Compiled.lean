import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Colimit congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraColimitCongruences/article.tex --lean tests/GapAlgebraColimitCongruences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraColimitCongruences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraColimitCongruences "article.tex" "fnv1a64:0e0b9f77a0b83e24" with GapAlgebraColimitCongruences.vocabulary
