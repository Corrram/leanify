import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a group presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupPresentationValues/article.tex --lean tests/GapGroupPresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupPresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupPresentationValues "article.tex" "fnv1a64:d0e4d8496a77bfb0" with GapGroupPresentationValues.vocabulary
