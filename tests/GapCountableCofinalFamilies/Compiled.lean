import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Meeting countably many cofinal sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCountableCofinalFamilies/article.tex --lean tests/GapCountableCofinalFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCountableCofinalFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCountableCofinalFamilies "article.tex" "fnv1a64:354781c4cdce5e75" with GapCountableCofinalFamilies.vocabulary
