import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): idempotent semirings and quantales, commutative rings without a unit
or associativity, pre-Lie and Jordan rings, star structures, sums of squares, the spectrum, and
notions of polynomials (segment B).
Regenerate the pin with

    lake exe leanify prepare tests/GapRings/article.tex --lean tests/GapRings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRings "article.tex" "fnv1a64:6e04eec09320f4d6" with GapRings.vocabulary
