import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structure maps over a common base.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructureMapPaths/article.tex --lean tests/GapStructureMapPaths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructureMapPaths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructureMapPaths "article.tex" "fnv1a64:6a2aae8074caf7ca" with GapStructureMapPaths.vocabulary
