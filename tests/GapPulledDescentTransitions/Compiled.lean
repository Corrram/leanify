import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transitions of a pulled back descent datum.
Regenerate the pin with

    lake exe leanify prepare tests/GapPulledDescentTransitions/article.tex --lean tests/GapPulledDescentTransitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPulledDescentTransitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPulledDescentTransitions "article.tex" "fnv1a64:d65b2c29f2328a20" with GapPulledDescentTransitions.vocabulary
