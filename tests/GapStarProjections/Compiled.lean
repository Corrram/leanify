import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subalgebras and star operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarProjections/article.tex --lean tests/GapStarProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarProjections "article.tex" "fnv1a64:32eb1fcace8dfc4f" with GapStarProjections.vocabulary
