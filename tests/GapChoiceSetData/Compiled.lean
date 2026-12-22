import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nondeterministic choices.
Regenerate the pin with

    lake exe leanify prepare tests/GapChoiceSetData/article.tex --lean tests/GapChoiceSetData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChoiceSetData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChoiceSetData "article.tex" "fnv1a64:d99bbdf9aa153a81" with GapChoiceSetData.vocabulary
