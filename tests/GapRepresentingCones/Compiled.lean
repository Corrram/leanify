import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing cones and cocones.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentingCones/article.tex --lean tests/GapRepresentingCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentingCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentingCones "article.tex" "fnv1a64:1f5972abb028b4ba" with GapRepresentingCones.vocabulary
