import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal composition and isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalHomActions/article.tex --lean tests/GapInternalHomActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalHomActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalHomActions "article.tex" "fnv1a64:c2b8e86cb0748da6" with GapInternalHomActions.vocabulary
