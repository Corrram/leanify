import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping an arrow by a whiskered right exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExactFunctorWhiskeredMaps/article.tex --lean tests/GapRightExactFunctorWhiskeredMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExactFunctorWhiskeredMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExactFunctorWhiskeredMaps "article.tex" "fnv1a64:a46325f32a29f4d7" with GapRightExactFunctorWhiskeredMaps.vocabulary
