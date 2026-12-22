import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an object from the sections of a coconstant sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconstantSectionValues/article.tex --lean tests/GapCoconstantSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconstantSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconstantSectionValues "article.tex" "fnv1a64:e3f780ac3153149e" with GapCoconstantSectionValues.vocabulary
