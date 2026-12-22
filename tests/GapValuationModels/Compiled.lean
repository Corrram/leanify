import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Valuative structures and module relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationModels/article.tex --lean tests/GapValuationModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationModels "article.tex" "fnv1a64:0c7a79eae0898b74" with GapValuationModels.vocabulary
