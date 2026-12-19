import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity composition with an adjoined initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithInitialArrowCompositionValues/article.tex --lean tests/GapWithInitialArrowCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithInitialArrowCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithInitialArrowCompositionValues "article.tex" "fnv1a64:7d740c39e96c8072" with GapWithInitialArrowCompositionValues.vocabulary
