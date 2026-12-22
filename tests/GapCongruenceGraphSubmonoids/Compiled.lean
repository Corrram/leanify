import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graphs of congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceGraphSubmonoids/article.tex --lean tests/GapCongruenceGraphSubmonoids/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceGraphSubmonoids.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceGraphSubmonoids "article.tex" "fnv1a64:ac4b58211f6e3903" with GapCongruenceGraphSubmonoids.vocabulary
