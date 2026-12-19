import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scheme theoretic images in affine targets.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineImageFactorizations/article.tex --lean tests/GapAffineImageFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineImageFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineImageFactorizations "article.tex" "fnv1a64:35576ce2c90fa9d9" with GapAffineImageFactorizations.vocabulary
