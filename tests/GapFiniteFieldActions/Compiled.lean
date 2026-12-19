import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed fields of finite groups of automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteFieldActions/article.tex --lean tests/GapFiniteFieldActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteFieldActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteFieldActions "article.tex" "fnv1a64:fb6a594bd0b1a6c3" with GapFiniteFieldActions.vocabulary
