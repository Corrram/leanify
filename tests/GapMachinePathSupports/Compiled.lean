import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): States visited by a transition.
Regenerate the pin with

    lake exe leanify prepare tests/GapMachinePathSupports/article.tex --lean tests/GapMachinePathSupports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMachinePathSupports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMachinePathSupports "article.tex" "fnv1a64:efaa6dab801e0c1f" with GapMachinePathSupports.vocabulary
