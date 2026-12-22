import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Topological realization of condensed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalTransposes/article.tex --lean tests/GapTopologicalTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalTransposes "article.tex" "fnv1a64:2ceaf4ec0e8e1122" with GapTopologicalTransposes.vocabulary
