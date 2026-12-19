import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left inclusion into a sum of functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFunctorSumComponents/article.tex --lean tests/GapLeftFunctorSumComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFunctorSumComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFunctorSumComponents "article.tex" "fnv1a64:dfc7386e0856fbff" with GapLeftFunctorSumComponents.vocabulary
