import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps defined on connected components.
Regenerate the pin with

    lake exe leanify prepare tests/GapComponentMaps/article.tex --lean tests/GapComponentMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComponentMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComponentMaps "article.tex" "fnv1a64:aac0d38910d2ce91" with GapComponentMaps.vocabulary
