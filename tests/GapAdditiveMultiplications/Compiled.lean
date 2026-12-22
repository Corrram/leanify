import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication as an additive endomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveMultiplications/article.tex --lean tests/GapAdditiveMultiplications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveMultiplications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveMultiplications "article.tex" "fnv1a64:c07f7c3bbc965854" with GapAdditiveMultiplications.vocabulary
