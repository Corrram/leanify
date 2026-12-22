import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The prescribed successor map of a sequence of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowSequenceSuccessorMaps/article.tex --lean tests/GapArrowSequenceSuccessorMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowSequenceSuccessorMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowSequenceSuccessorMaps "article.tex" "fnv1a64:9a5ff62a1c4594e4" with GapArrowSequenceSuccessorMaps.vocabulary
