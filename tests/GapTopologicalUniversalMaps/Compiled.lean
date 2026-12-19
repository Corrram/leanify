import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring continuous maps through kernels and cokernels.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalUniversalMaps/article.tex --lean tests/GapTopologicalUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalUniversalMaps "article.tex" "fnv1a64:0680673a2942d55e" with GapTopologicalUniversalMaps.vocabulary
