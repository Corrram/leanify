import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integer boxes with finitely supported endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSupportIntervals/article.tex --lean tests/GapFiniteSupportIntervals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSupportIntervals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSupportIntervals "article.tex" "fnv1a64:5a2e8d52ad82cc95" with GapFiniteSupportIntervals.vocabulary
