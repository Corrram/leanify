import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the monadic unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadicRightAdjointNaturalityComponent/article.tex --lean tests/GapMonadicRightAdjointNaturalityComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadicRightAdjointNaturalityComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadicRightAdjointNaturalityComponent "article.tex" "fnv1a64:c830a22051eb9269" with GapMonadicRightAdjointNaturalityComponent.vocabulary
