import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nested subpresheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresheafFlags/article.tex --lean tests/GapModulePresheafFlags/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresheafFlags.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresheafFlags "article.tex" "fnv1a64:33855c96ad3f0433" with GapModulePresheafFlags.vocabulary
