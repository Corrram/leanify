import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Segments of the long exact sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortHomologySequenceSegments/article.tex --lean tests/GapShortHomologySequenceSegments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortHomologySequenceSegments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortHomologySequenceSegments "article.tex" "fnv1a64:067f23685d537368" with GapShortHomologySequenceSegments.vocabulary
