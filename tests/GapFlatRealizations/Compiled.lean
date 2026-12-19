import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Realizing flat modules inside a faithful algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapFlatRealizations/article.tex --lean tests/GapFlatRealizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFlatRealizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFlatRealizations "article.tex" "fnv1a64:8bbbf130a47379c2" with GapFlatRealizations.vocabulary
