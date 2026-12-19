import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The additive hom correspondence of an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionAdditiveCorrespondence/article.tex --lean tests/GapAdjunctionAdditiveCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionAdditiveCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionAdditiveCorrespondence "article.tex" "fnv1a64:8c6eeae62da6b472" with GapAdjunctionAdditiveCorrespondence.vocabulary
