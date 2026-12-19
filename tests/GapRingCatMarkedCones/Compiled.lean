import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingCatMarkedCones/article.tex --lean tests/GapRingCatMarkedCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingCatMarkedCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingCatMarkedCones "article.tex" "fnv1a64:29ec689e6a97d7b2" with GapRingCatMarkedCones.vocabulary
