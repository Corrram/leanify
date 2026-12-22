import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universe lifts of abelian group colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupColimitQuotientLifts/article.tex --lean tests/GapGroupColimitQuotientLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupColimitQuotientLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupColimitQuotientLifts "article.tex" "fnv1a64:8b1ad625e005796d" with GapGroupColimitQuotientLifts.vocabulary
