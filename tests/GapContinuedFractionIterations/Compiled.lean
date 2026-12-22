import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iteration of the continued fraction algorithm.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuedFractionIterations/article.tex --lean tests/GapContinuedFractionIterations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuedFractionIterations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuedFractionIterations "article.tex" "fnv1a64:ac3e7a15cda84db1" with GapContinuedFractionIterations.vocabulary
