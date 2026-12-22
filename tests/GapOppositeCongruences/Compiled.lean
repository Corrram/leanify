import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruences on opposite monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeCongruences/article.tex --lean tests/GapOppositeCongruences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeCongruences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeCongruences "article.tex" "fnv1a64:a810c0633cab098a" with GapOppositeCongruences.vocabulary
