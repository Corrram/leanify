import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions of closed subschemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedSubschemeInclusions/article.tex --lean tests/GapClosedSubschemeInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedSubschemeInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedSubschemeInclusions "article.tex" "fnv1a64:db12e7df754a2634" with GapClosedSubschemeInclusions.vocabulary
