import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization of the action on a pair of arrows for a left action.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftMonoidalActionComposite/article.tex --lean tests/GapLeftMonoidalActionComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftMonoidalActionComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftMonoidalActionComposite "article.tex" "fnv1a64:21781b6831dfa5ad" with GapLeftMonoidalActionComposite.vocabulary
