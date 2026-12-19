import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component maps of the comparison over a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverComparisonComponents/article.tex --lean tests/GapDenseHypercoverComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverComparisonComponents "article.tex" "fnv1a64:562c5efde154730e" with GapDenseHypercoverComparisonComponents.vocabulary
