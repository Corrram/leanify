import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Hom bifunctor acts by composition on both sides.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomBifunctorArrowValues/article.tex --lean tests/GapHomBifunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomBifunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomBifunctorArrowValues "article.tex" "fnv1a64:ca0b79fed335ea0e" with GapHomBifunctorArrowValues.vocabulary
