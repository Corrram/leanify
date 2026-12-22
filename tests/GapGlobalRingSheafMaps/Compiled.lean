import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Global scalar restriction and sheaf morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalRingSheafMaps/article.tex --lean tests/GapGlobalRingSheafMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalRingSheafMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalRingSheafMaps "article.tex" "fnv1a64:cd06edc9087621dc" with GapGlobalRingSheafMaps.vocabulary
