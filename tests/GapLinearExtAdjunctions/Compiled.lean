import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linearity of the Ext adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearExtAdjunctions/article.tex --lean tests/GapLinearExtAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearExtAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearExtAdjunctions "article.tex" "fnv1a64:b506473daa504ab4" with GapLinearExtAdjunctions.vocabulary
