import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Deterministic transitions and simulations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransitionSystems/article.tex --lean tests/GapTransitionSystems/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransitionSystems.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransitionSystems "article.tex" "fnv1a64:f4e8988b8b863e05" with GapTransitionSystems.vocabulary
