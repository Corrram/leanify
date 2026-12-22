import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left leg of a comparison of spans with specified leg classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSpanComparison/article.tex --lean tests/GapRestrictedSpanComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSpanComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSpanComparison "article.tex" "fnv1a64:936387316c356912" with GapRestrictedSpanComparison.vocabulary
