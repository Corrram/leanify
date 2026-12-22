import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity constraints of an oplax functor to a locally groupoidal bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxLocallyGroupoidValues/article.tex --lean tests/GapOplaxLocallyGroupoidValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxLocallyGroupoidValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxLocallyGroupoidValues "article.tex" "fnv1a64:6ed597cdb4a7b3a7" with GapOplaxLocallyGroupoidValues.vocabulary
