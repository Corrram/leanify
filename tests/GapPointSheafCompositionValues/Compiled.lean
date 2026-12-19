import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Taking fibers after composing a sheaf with a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointSheafCompositionValues/article.tex --lean tests/GapPointSheafCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointSheafCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointSheafCompositionValues "article.tex" "fnv1a64:25119b544e1ee885" with GapPointSheafCompositionValues.vocabulary
