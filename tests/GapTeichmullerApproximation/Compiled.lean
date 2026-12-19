import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Teichmüller representatives and their approximations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTeichmullerApproximation/article.tex --lean tests/GapTeichmullerApproximation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTeichmullerApproximation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTeichmullerApproximation "article.tex" "fnv1a64:464e8626d4d0df55" with GapTeichmullerApproximation.vocabulary
