import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal property of abelian group images.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianImageLifts/article.tex --lean tests/GapAbelianImageLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianImageLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianImageLifts "article.tex" "fnv1a64:2bdfc614e458ab4a" with GapAbelianImageLifts.vocabulary
