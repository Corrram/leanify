import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication of induced endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedEndProducts/article.tex --lean tests/GapInducedEndProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedEndProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedEndProducts "article.tex" "fnv1a64:71e9aa6c665a5b0c" with GapInducedEndProducts.vocabulary
