import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections of compatible families.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddGrpCatSectionProjections/article.tex --lean tests/GapAddGrpCatSectionProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddGrpCatSectionProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddGrpCatSectionProjections "article.tex" "fnv1a64:22aba6ae0aaa6a63" with GapAddGrpCatSectionProjections.vocabulary
