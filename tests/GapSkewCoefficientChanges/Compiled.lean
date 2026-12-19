import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing a coefficient in a skew polynomial.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkewCoefficientChanges/article.tex --lean tests/GapSkewCoefficientChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkewCoefficientChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkewCoefficientChanges "article.tex" "fnv1a64:9a0b6f140707b028" with GapSkewCoefficientChanges.vocabulary
