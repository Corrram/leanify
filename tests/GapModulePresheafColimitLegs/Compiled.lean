import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Colimits of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresheafColimitLegs/article.tex --lean tests/GapModulePresheafColimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresheafColimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresheafColimitLegs "article.tex" "fnv1a64:62d531a7c7b8c2d5" with GapModulePresheafColimitLegs.vocabulary
