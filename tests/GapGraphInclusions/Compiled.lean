import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced subgraph inclusions and trail edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphInclusions/article.tex --lean tests/GapGraphInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphInclusions "article.tex" "fnv1a64:9d53c818d548e5ce" with GapGraphInclusions.vocabulary
