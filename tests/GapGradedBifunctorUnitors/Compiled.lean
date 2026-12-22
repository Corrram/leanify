import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of graded unitors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedBifunctorUnitors/article.tex --lean tests/GapGradedBifunctorUnitors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedBifunctorUnitors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedBifunctorUnitors "article.tex" "fnv1a64:258813a431475817" with GapGradedBifunctorUnitors.vocabulary
