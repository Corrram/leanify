import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two composable formal morphisms in a free monoidal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeMonoidalCompositionRepresentatives/article.tex --lean tests/GapFreeMonoidalCompositionRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeMonoidalCompositionRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeMonoidalCompositionRepresentatives "article.tex" "fnv1a64:0f440cd92b048d23" with GapFreeMonoidalCompositionRepresentatives.vocabulary
