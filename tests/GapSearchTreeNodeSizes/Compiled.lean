import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sizes stored at tree nodes.
Regenerate the pin with

    lake exe leanify prepare tests/GapSearchTreeNodeSizes/article.tex --lean tests/GapSearchTreeNodeSizes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSearchTreeNodeSizes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSearchTreeNodeSizes "article.tex" "fnv1a64:82cc31e925834937" with GapSearchTreeNodeSizes.vocabulary
