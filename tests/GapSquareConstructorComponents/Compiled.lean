import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a two-square.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareConstructorComponents/article.tex --lean tests/GapSquareConstructorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareConstructorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareConstructorComponents "article.tex" "fnv1a64:984310a70f1108c5" with GapSquareConstructorComponents.vocabulary
