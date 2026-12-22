import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a morphism between categorical squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalSquareProjections/article.tex --lean tests/GapCategoricalSquareProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalSquareProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalSquareProjections "article.tex" "fnv1a64:86a039a1d8c425c5" with GapCategoricalSquareProjections.vocabulary
