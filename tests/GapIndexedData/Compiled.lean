import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indexed tensors, presentations and Hahn sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedData/article.tex --lean tests/GapIndexedData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedData "article.tex" "fnv1a64:1b2367b42f2ae21f" with GapIndexedData.vocabulary
