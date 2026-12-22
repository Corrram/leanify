import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing arrows in degree zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroShiftRepresentatives/article.tex --lean tests/GapZeroShiftRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroShiftRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroShiftRepresentatives "article.tex" "fnv1a64:c8eaab7a9083fa30" with GapZeroShiftRepresentatives.vocabulary
