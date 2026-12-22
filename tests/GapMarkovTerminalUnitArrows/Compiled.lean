import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of discard in a Markov category.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkovTerminalUnitArrows/article.tex --lean tests/GapMarkovTerminalUnitArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkovTerminalUnitArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkovTerminalUnitArrows "article.tex" "fnv1a64:34d5e3a8fb49190a" with GapMarkovTerminalUnitArrows.vocabulary
