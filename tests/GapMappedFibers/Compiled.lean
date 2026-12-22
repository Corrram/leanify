import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of fibers under a cocontinuous functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedFibers/article.tex --lean tests/GapMappedFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedFibers "article.tex" "fnv1a64:a00c51708009c8e6" with GapMappedFibers.vocabulary
