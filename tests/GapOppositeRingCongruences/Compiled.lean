import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ring congruences under opposite multiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeRingCongruences/article.tex --lean tests/GapOppositeRingCongruences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeRingCongruences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeRingCongruences "article.tex" "fnv1a64:f59c07e461b25a30" with GapOppositeRingCongruences.vocabulary
