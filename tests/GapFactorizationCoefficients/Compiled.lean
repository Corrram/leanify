import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substituting the coefficients of a product.
Regenerate the pin with

    lake exe leanify prepare tests/GapFactorizationCoefficients/article.tex --lean tests/GapFactorizationCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFactorizationCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFactorizationCoefficients "article.tex" "fnv1a64:c3031c21c62a0c85" with GapFactorizationCoefficients.vocabulary
