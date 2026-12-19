import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a comparison of squares over a cospan.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalPullbackSquareComponent/article.tex --lean tests/GapCategoricalPullbackSquareComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalPullbackSquareComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalPullbackSquareComponent "article.tex" "fnv1a64:547e55cc6a9f7e1c" with GapCategoricalPullbackSquareComponent.vocabulary
