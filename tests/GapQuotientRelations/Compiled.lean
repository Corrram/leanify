import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations on quotient structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientRelations/article.tex --lean tests/GapQuotientRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientRelations "article.tex" "fnv1a64:54d40f13fc4c8f2c" with GapQuotientRelations.vocabulary
