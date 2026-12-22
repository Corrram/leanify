import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutativity in a transformation of cospans.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanTransforms/article.tex --lean tests/GapCospanTransforms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanTransforms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanTransforms "article.tex" "fnv1a64:40bb5c22953ea06c" with GapCospanTransforms.vocabulary
