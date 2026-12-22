import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of two naturality squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapNaturalityPropertyComposites/article.tex --lean tests/GapNaturalityPropertyComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNaturalityPropertyComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNaturalityPropertyComposites "article.tex" "fnv1a64:d14113677b848626" with GapNaturalityPropertyComposites.vocabulary
