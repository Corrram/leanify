import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping an arrow by a whiskered left exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExactFunctorWhiskeredMaps/article.tex --lean tests/GapLeftExactFunctorWhiskeredMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExactFunctorWhiskeredMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExactFunctorWhiskeredMaps "article.tex" "fnv1a64:a26abb0ac37a97b2" with GapLeftExactFunctorWhiskeredMaps.vocabulary
