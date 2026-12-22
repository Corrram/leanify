import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent along a congruence quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceMapDescent/article.tex --lean tests/GapCongruenceMapDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceMapDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceMapDescent "article.tex" "fnv1a64:b399e3238d067a7d" with GapCongruenceMapDescent.vocabulary
