import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sections on light profinite spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapLightFiniteSections/article.tex --lean tests/GapLightFiniteSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLightFiniteSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLightFiniteSections "article.tex" "fnv1a64:399982aadc553a6a" with GapLightFiniteSections.vocabulary
