import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of an isomorphism as an arrow of the core.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoreInverseArrow/article.tex --lean tests/GapCoreInverseArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoreInverseArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoreInverseArrow "article.tex" "fnv1a64:02ea410b5ce214f5" with GapCoreInverseArrow.vocabulary
