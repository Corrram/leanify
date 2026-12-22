import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object of an oplax comonad.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxComonadBicategoryValues/article.tex --lean tests/GapOplaxComonadBicategoryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxComonadBicategoryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxComonadBicategoryValues "article.tex" "fnv1a64:095f9decc39ad3b3" with GapOplaxComonadBicategoryValues.vocabulary
