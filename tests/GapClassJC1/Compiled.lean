import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC2): unions, intersections and power classes of ZFC classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassJC1/article.tex --lean tests/GapClassJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassJC1 "article.tex" "fnv1a64:4aa114622ec80b58" with GapClassJC1.vocabulary
