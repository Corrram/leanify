import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through chosen ends and coends.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenEndLifts/article.tex --lean tests/GapChosenEndLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenEndLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenEndLifts "article.tex" "fnv1a64:bb45d936ae2314fa" with GapChosenEndLifts.vocabulary
