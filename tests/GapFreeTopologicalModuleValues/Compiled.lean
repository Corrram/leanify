import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free topological modules on a continuous map.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTopologicalModuleValues/article.tex --lean tests/GapFreeTopologicalModuleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTopologicalModuleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTopologicalModuleValues "article.tex" "fnv1a64:5fbb695522151f65" with GapFreeTopologicalModuleValues.vocabulary
