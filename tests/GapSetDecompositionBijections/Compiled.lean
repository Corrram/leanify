import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Set decompositions by membership.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetDecompositionBijections/article.tex --lean tests/GapSetDecompositionBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetDecompositionBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetDecompositionBijections "article.tex" "fnv1a64:7f3cfe2b35e26ab2" with GapSetDecompositionBijections.vocabulary
