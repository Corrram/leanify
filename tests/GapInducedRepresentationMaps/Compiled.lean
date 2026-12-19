import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induction along a group homomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedRepresentationMaps/article.tex --lean tests/GapInducedRepresentationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedRepresentationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedRepresentationMaps "article.tex" "fnv1a64:e31a0ab4d218183f" with GapInducedRepresentationMaps.vocabulary
