import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping an arrow by a whiskered exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactFunctorWhiskeredMaps/article.tex --lean tests/GapExactFunctorWhiskeredMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactFunctorWhiskeredMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactFunctorWhiskeredMaps "article.tex" "fnv1a64:1a60c61479af9c8d" with GapExactFunctorWhiskeredMaps.vocabulary
