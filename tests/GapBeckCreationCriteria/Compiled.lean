import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Creation criteria for monadicity and comonadicity.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckCreationCriteria/article.tex --lean tests/GapBeckCreationCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckCreationCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckCreationCriteria "article.tex" "fnv1a64:b68a0fedd32740a8" with GapBeckCreationCriteria.vocabulary
