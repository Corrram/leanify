import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal property of sheafification of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafificationMaps/article.tex --lean tests/GapModuleSheafificationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafificationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafificationMaps "article.tex" "fnv1a64:cf21d31ef7e778a9" with GapModuleSheafificationMaps.vocabulary
