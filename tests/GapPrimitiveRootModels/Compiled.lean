import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Minimal polynomial models of primitive field extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimitiveRootModels/article.tex --lean tests/GapPrimitiveRootModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimitiveRootModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimitiveRootModels "article.tex" "fnv1a64:a06a2677ebced3cc" with GapPrimitiveRootModels.vocabulary
