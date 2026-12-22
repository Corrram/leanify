import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing open bases and taking neighborhoods.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalBasisRealizers/article.tex --lean tests/GapTopologicalBasisRealizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalBasisRealizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalBasisRealizers "article.tex" "fnv1a64:2f8a87f969885ae5" with GapTopologicalBasisRealizers.vocabulary
