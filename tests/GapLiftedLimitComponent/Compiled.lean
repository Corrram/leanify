import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal component of a lifted limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedLimitComponent/article.tex --lean tests/GapLiftedLimitComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedLimitComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedLimitComponent "article.tex" "fnv1a64:56416365a2c687ea" with GapLiftedLimitComponent.vocabulary
