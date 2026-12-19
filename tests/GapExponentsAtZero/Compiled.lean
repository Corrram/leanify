import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal exponentials and the bottom element.
Regenerate the pin with

    lake exe leanify prepare tests/GapExponentsAtZero/article.tex --lean tests/GapExponentsAtZero/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExponentsAtZero.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExponentsAtZero "article.tex" "fnv1a64:7c8555c05ebe6f15" with GapExponentsAtZero.vocabulary
