import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear families of endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearPencils/article.tex --lean tests/GapLinearPencils/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearPencils.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearPencils "article.tex" "fnv1a64:f95e5b9023b9ef24" with GapLinearPencils.vocabulary
