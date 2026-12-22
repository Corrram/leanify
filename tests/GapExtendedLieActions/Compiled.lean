import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Scalar extension of Lie algebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedLieActions/article.tex --lean tests/GapExtendedLieActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedLieActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedLieActions "article.tex" "fnv1a64:33c343c586fe00a5" with GapExtendedLieActions.vocabulary
