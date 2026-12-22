import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the right Kan preservation isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanPreservationComponentValues/article.tex --lean tests/GapRightKanPreservationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanPreservationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanPreservationComponentValues "article.tex" "fnv1a64:55653516dc2406d5" with GapRightKanPreservationComponentValues.vocabulary
