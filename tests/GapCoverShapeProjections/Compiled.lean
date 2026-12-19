import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The domains of a covering relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverShapeProjections/article.tex --lean tests/GapCoverShapeProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverShapeProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverShapeProjections "article.tex" "fnv1a64:f5289dcccd2abfe0" with GapCoverShapeProjections.vocabulary
