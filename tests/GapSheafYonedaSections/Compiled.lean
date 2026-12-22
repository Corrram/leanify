import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and representable sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafYonedaSections/article.tex --lean tests/GapSheafYonedaSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafYonedaSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafYonedaSections "article.tex" "fnv1a64:0f57f36e831c87ea" with GapSheafYonedaSections.vocabulary
