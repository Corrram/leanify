import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger about the chosen limit and colimit of a functor into a category with limits or colimits (`the limit of $F$`, `the limit projection of $F$ at $j$`, `the colimit of $F$`, `the colimit inclusion of $F$ at $j$`: Mathlib `limit F`, `limit.π F j`, `colimit F`, `colimit.ι F j`).
Regenerate the pin with

    lake exe leanify prepare tests/GapCatU9/article.tex --lean tests/GapCatU9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatU9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatU9 "article.tex" "fnv1a64:4e31fda793054900" with GapCatU9.vocabulary
