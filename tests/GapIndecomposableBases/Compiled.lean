import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Indecomposable bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndecomposableBases/article.tex --lean tests/GapIndecomposableBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndecomposableBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndecomposableBases "article.tex" "fnv1a64:e15e42dbf4474d76" with GapIndecomposableBases.vocabulary
