import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free bases in coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedGroupCoproducts/article.tex --lean tests/GapBasedGroupCoproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedGroupCoproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedGroupCoproducts "article.tex" "fnv1a64:7d716fcd1889ae63" with GapBasedGroupCoproducts.vocabulary
