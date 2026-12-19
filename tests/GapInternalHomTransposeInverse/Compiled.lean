import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the tensor hom correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalHomTransposeInverse/article.tex --lean tests/GapInternalHomTransposeInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalHomTransposeInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalHomTransposeInverse "article.tex" "fnv1a64:156aefcca2c625b4" with GapInternalHomTransposeInverse.vocabulary
