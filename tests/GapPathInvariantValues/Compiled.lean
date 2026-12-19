import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Path invariant functions on connected components.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathInvariantValues/article.tex --lean tests/GapPathInvariantValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathInvariantValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathInvariantValues "article.tex" "fnv1a64:b6a5ecbf4748a859" with GapPathInvariantValues.vocabulary
