import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebras as monoids in modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalModuleMonoids/article.tex --lean tests/GapInternalModuleMonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalModuleMonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalModuleMonoids "article.tex" "fnv1a64:537dcacff9aa658c" with GapInternalModuleMonoids.vocabulary
