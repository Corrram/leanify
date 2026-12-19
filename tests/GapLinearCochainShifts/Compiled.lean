import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear changes of cochain degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearCochainShifts/article.tex --lean tests/GapLinearCochainShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearCochainShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearCochainShifts "article.tex" "fnv1a64:cb8d2dee595a552e" with GapLinearCochainShifts.vocabulary
