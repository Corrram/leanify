import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subgroups, bases and transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupConstructions/article.tex --lean tests/GapGroupConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupConstructions "article.tex" "fnv1a64:3ea4e1b6a0566d29" with GapGroupConstructions.vocabulary
