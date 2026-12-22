import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Open immersions and inverse images.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenSubschemeMaps/article.tex --lean tests/GapOpenSubschemeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenSubschemeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenSubschemeMaps "article.tex" "fnv1a64:46f8090ae464dcd6" with GapOpenSubschemeMaps.vocabulary
