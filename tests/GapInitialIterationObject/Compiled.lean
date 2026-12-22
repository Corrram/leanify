import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A transfinite iteration begins at the prescribed starting object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialIterationObject/article.tex --lean tests/GapInitialIterationObject/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialIterationObject.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialIterationObject "article.tex" "fnv1a64:716115d3b9c8fb97" with GapInitialIterationObject.vocabulary
