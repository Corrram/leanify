import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a map between formal summands of functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiEmbeddingArrowValues/article.tex --lean tests/GapKaroubiEmbeddingArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiEmbeddingArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiEmbeddingArrowValues "article.tex" "fnv1a64:4a77cc6ceb6a7f6a" with GapKaroubiEmbeddingArrowValues.vocabulary
