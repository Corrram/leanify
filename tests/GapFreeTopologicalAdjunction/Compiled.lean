import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free topological module generators and adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTopologicalAdjunction/article.tex --lean tests/GapFreeTopologicalAdjunction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTopologicalAdjunction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTopologicalAdjunction "article.tex" "fnv1a64:2865aeba2a917bd8" with GapFreeTopologicalAdjunction.vocabulary
