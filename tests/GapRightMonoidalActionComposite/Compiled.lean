import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization of the action on a pair of arrows for a right action.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightMonoidalActionComposite/article.tex --lean tests/GapRightMonoidalActionComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightMonoidalActionComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightMonoidalActionComposite "article.tex" "fnv1a64:7d44791b2dccdcd2" with GapRightMonoidalActionComposite.vocabulary
