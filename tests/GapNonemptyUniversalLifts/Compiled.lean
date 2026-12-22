import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting nonempty diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonemptyUniversalLifts/article.tex --lean tests/GapNonemptyUniversalLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonemptyUniversalLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonemptyUniversalLifts "article.tex" "fnv1a64:5135a7a24f2c9044" with GapNonemptyUniversalLifts.vocabulary
