import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First homology with trivial action.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialFirstHomology/article.tex --lean tests/GapTrivialFirstHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialFirstHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialFirstHomology "article.tex" "fnv1a64:d837cc37a85edc03" with GapTrivialFirstHomology.vocabulary
