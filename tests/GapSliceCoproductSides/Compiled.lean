import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map of a coproduct in a slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceCoproductSides/article.tex --lean tests/GapSliceCoproductSides/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceCoproductSides.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceCoproductSides "article.tex" "fnv1a64:5e6d1454b4d6cc8c" with GapSliceCoproductSides.vocabulary
