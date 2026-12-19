import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functions with integral values.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralRestrictions/article.tex --lean tests/GapIntegralRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralRestrictions "article.tex" "fnv1a64:5e25758f4ca9413a" with GapIntegralRestrictions.vocabulary
