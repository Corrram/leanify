import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Numerator of a composite of left fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionCompositeNumerators/article.tex --lean tests/GapLeftFractionCompositeNumerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionCompositeNumerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionCompositeNumerators "article.tex" "fnv1a64:5fed1520529d13aa" with GapLeftFractionCompositeNumerators.vocabulary
