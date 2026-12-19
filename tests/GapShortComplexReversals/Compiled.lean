import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing short complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortComplexReversals/article.tex --lean tests/GapShortComplexReversals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortComplexReversals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortComplexReversals "article.tex" "fnv1a64:2cef58e35fde3d2e" with GapShortComplexReversals.vocabulary
