import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linearization of the one point action.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearizedPoint/article.tex --lean tests/GapLinearizedPoint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearizedPoint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearizedPoint "article.tex" "fnv1a64:acd06864d7d1fd5c" with GapLinearizedPoint.vocabulary
