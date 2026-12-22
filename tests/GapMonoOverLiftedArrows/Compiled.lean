import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The domain isomorphism of a lifted mono square.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverLiftedArrows/article.tex --lean tests/GapMonoOverLiftedArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverLiftedArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverLiftedArrows "article.tex" "fnv1a64:242e53015b82f7ad" with GapMonoOverLiftedArrows.vocabulary
