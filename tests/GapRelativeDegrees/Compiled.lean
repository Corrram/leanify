import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite relative degrees of subfields.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeDegrees/article.tex --lean tests/GapRelativeDegrees/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeDegrees.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeDegrees "article.tex" "fnv1a64:b8ea4c27dfc3e642" with GapRelativeDegrees.vocabulary
