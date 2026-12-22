import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensoring identity maps in the monoidal center.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalCenterIdentities/article.tex --lean tests/GapMonoidalCenterIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalCenterIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalCenterIdentities "article.tex" "fnv1a64:b08a19ea585fef42" with GapMonoidalCenterIdentities.vocabulary
