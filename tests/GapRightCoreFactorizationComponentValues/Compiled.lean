import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Core factorization under postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightCoreFactorizationComponentValues/article.tex --lean tests/GapRightCoreFactorizationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightCoreFactorizationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightCoreFactorizationComponentValues "article.tex" "fnv1a64:625d5058412f7f50" with GapRightCoreFactorizationComponentValues.vocabulary
