import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degree zero square of a map of projective resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveResolutionMapComponent/article.tex --lean tests/GapProjectiveResolutionMapComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveResolutionMapComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveResolutionMapComponent "article.tex" "fnv1a64:812893cc5b3e67f7" with GapProjectiveResolutionMapComponent.vocabulary
