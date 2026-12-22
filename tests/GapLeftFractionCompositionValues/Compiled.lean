import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite class of two left fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionCompositionValues/article.tex --lean tests/GapLeftFractionCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionCompositionValues "article.tex" "fnv1a64:24f210272567d196" with GapLeftFractionCompositionValues.vocabulary
