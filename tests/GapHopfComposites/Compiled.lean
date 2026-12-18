import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of Hopf algebra composites.
Regenerate the pin with

    lake exe leanify prepare tests/GapHopfComposites/article.tex --lean tests/GapHopfComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHopfComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHopfComposites "article.tex" "fnv1a64:e9054ef3ac2e9e86" with GapHopfComposites.vocabulary
