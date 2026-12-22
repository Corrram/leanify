import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of an amalgamation along a pulled back member of a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresievePullbackAmalgamation/article.tex --lean tests/GapPresievePullbackAmalgamation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresievePullbackAmalgamation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresievePullbackAmalgamation "article.tex" "fnv1a64:fcf4fb4782a6dff5" with GapPresievePullbackAmalgamation.vocabulary
