import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficients in finite presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteRelationCoefficients/article.tex --lean tests/GapFiniteRelationCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteRelationCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteRelationCoefficients "article.tex" "fnv1a64:b622434462a02ba5" with GapFiniteRelationCoefficients.vocabulary
