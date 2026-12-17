import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Separating the last component of a type vector.
Regenerate the pin with

    lake exe leanify prepare tests/GapLastComponentData/article.tex --lean tests/GapLastComponentData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLastComponentData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLastComponentData "article.tex" "fnv1a64:325a27e7bd61a320" with GapLastComponentData.vocabulary
