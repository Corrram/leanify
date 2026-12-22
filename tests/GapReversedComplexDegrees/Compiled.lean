import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversal of complex degrees.
Regenerate the pin with

    lake exe leanify prepare tests/GapReversedComplexDegrees/article.tex --lean tests/GapReversedComplexDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReversedComplexDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReversedComplexDegrees "article.tex" "fnv1a64:1becf85447378adb" with GapReversedComplexDegrees.vocabulary
