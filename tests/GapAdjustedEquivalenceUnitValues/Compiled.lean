import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjusted unit satisfies the triangle identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjustedEquivalenceUnitValues/article.tex --lean tests/GapAdjustedEquivalenceUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjustedEquivalenceUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjustedEquivalenceUnitValues "article.tex" "fnv1a64:a428d0cc9e2d243a" with GapAdjustedEquivalenceUnitValues.vocabulary
