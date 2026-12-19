import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresheafLimitLegs/article.tex --lean tests/GapModulePresheafLimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresheafLimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresheafLimitLegs "article.tex" "fnv1a64:06c8d965853bc5e3" with GapModulePresheafLimitLegs.vocabulary
