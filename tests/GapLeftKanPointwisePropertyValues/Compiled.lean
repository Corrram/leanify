import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise left extension at a chosen object.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanPointwisePropertyValues/article.tex --lean tests/GapLeftKanPointwisePropertyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanPointwisePropertyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanPointwisePropertyValues "article.tex" "fnv1a64:c0c7a4c1228796a6" with GapLeftKanPointwisePropertyValues.vocabulary
