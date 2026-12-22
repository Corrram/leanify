import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of sheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresheafMaps/article.tex --lean tests/GapModulePresheafMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresheafMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresheafMaps "article.tex" "fnv1a64:9e1287a436df0d62" with GapModulePresheafMaps.vocabulary
