import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both summands lie below their join.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectJoinFunctors/article.tex --lean tests/GapSubobjectJoinFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectJoinFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectJoinFunctors "article.tex" "fnv1a64:0ce43025c8dcf98b" with GapSubobjectJoinFunctors.vocabulary
