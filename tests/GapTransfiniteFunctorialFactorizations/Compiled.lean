import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): transfinite functorial factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteFunctorialFactorizations/article.tex --lean tests/GapTransfiniteFunctorialFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteFunctorialFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteFunctorialFactorizations "article.tex" "fnv1a64:3c5f76d88cfef967" with GapTransfiniteFunctorialFactorizations.vocabulary
