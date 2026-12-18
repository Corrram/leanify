import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units of quotient monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientUnits/article.tex --lean tests/GapQuotientUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientUnits "article.tex" "fnv1a64:248f7519fcb2027c" with GapQuotientUnits.vocabulary
