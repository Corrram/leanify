import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Leading terms and power series coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaurentCoefficientTests/article.tex --lean tests/GapLaurentCoefficientTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaurentCoefficientTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaurentCoefficientTests "article.tex" "fnv1a64:c569bfc20127630a" with GapLaurentCoefficientTests.vocabulary
