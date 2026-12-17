import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complete types.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteTypeData/article.tex --lean tests/GapCompleteTypeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteTypeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteTypeData "article.tex" "fnv1a64:23591dc1f80b6e1d" with GapCompleteTypeData.vocabulary
