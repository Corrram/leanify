import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indexing finite blocks and two coordinates.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteBlockIndices/article.tex --lean tests/GapFiniteBlockIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteBlockIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteBlockIndices "article.tex" "fnv1a64:3b94e370c2c6c4af" with GapFiniteBlockIndices.vocabulary
