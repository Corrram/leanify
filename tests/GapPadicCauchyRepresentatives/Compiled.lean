import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rational Cauchy representatives for p-adic numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPadicCauchyRepresentatives/article.tex --lean tests/GapPadicCauchyRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPadicCauchyRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPadicCauchyRepresentatives "article.tex" "fnv1a64:4e5c17c03058d2f3" with GapPadicCauchyRepresentatives.vocabulary
