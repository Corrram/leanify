import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting projected subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaSubobjectLifts/article.tex --lean tests/GapCommaSubobjectLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaSubobjectLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaSubobjectLifts "article.tex" "fnv1a64:2d23c1e15edd1f5c" with GapCommaSubobjectLifts.vocabulary
