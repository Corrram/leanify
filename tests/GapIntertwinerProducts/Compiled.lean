import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and compositions of intertwiners.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntertwinerProducts/article.tex --lean tests/GapIntertwinerProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntertwinerProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntertwinerProducts "article.tex" "fnv1a64:5df030c22df73b9d" with GapIntertwinerProducts.vocabulary
